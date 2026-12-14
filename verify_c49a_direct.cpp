// Standalone clean-room C++17 exact integer verifier for Problem 49a (C_49).
// Zero external libraries. Zero floating-point arithmetic. Zero shared code
// with verify_c49a_exact.py.
//
// Independently parses cert_c49a_record.json, expands all 105,486 literal
// 26-bit masks of B26, runs a direct non-memoized flat-array binary trie
// (bits 25 down to 2) to verify strong sunflower-freeness of B26 and J50,
// checks all 37 pendant families and all 32 product boxes (single, pair,
// and triple conflicts) using explicit per-bit weight != 2 tests, and uses
// a self-contained base-10^9 BigUInt engine to certify both the exact
// algebraic radical inequality and the 44-squaring directed-rounding finite
// chain bound.
//
// Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: @l4rp7)

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

[[noreturn]] void fail(const std::string& msg) {
    std::cerr << "VERIFICATION FAILED: " << msg << "\n";
    std::exit(1);
}

template <typename T>
void check_eq(const std::string& label, const T& got, const T& expected) {
    if (!(got == expected)) {
        std::ostringstream oss;
        oss << label << ": mismatch";
        fail(oss.str());
    }
    std::cout << "[PASS] " << label << ": " << got << "\n";
}

// ---------------------------------------------------------------------------
// Minimal strict JSON DOM parser (standard C++17 only)
// ---------------------------------------------------------------------------
struct JsonVal {
    enum Type { Null, Bool, Int, Str, Arr, Obj } type = Null;
    bool bval = false;
    int64_t ival = 0;
    std::string sval;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;

    const JsonVal& at(const std::string& k) const {
        if (type != Obj) fail("JSON expected object for key " + k);
        auto it = obj.find(k);
        if (it == obj.end()) fail("JSON missing key: " + k);
        return it->second;
    }
    int64_t as_int(const std::string& ctx) const {
        if (type != Int) fail("JSON expected integer for " + ctx);
        return ival;
    }
    const std::string& as_str(const std::string& ctx) const {
        if (type != Str) fail("JSON expected string for " + ctx);
        return sval;
    }
    const std::vector<JsonVal>& as_arr(const std::string& ctx) const {
        if (type != Arr) fail("JSON expected array for " + ctx);
        return arr;
    }
};

class JsonParser {
    const std::string& s_;
    size_t i_ = 0;

    void skip_ws() {
        while (i_ < s_.size() && (s_[i_] == ' ' || s_[i_] == '\n' || s_[i_] == '\r' || s_[i_] == '\t')) {
            ++i_;
        }
    }
    char peek() {
        skip_ws();
        if (i_ >= s_.size()) fail("Unexpected EOF in JSON");
        return s_[i_];
    }
    std::string parse_str() {
        if (peek() != '"') fail("Expected '\"' in JSON");
        ++i_;
        std::string out;
        while (i_ < s_.size()) {
            char c = s_[i_++];
            if (c == '"') return out;
            if (c == '\\') {
                if (i_ >= s_.size()) fail("Unterminated escape in JSON");
                char e = s_[i_++];
                switch (e) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    default: fail("Unsupported escape in JSON");
                }
            } else {
                out.push_back(c);
            }
        }
        fail("Unterminated string in JSON");
    }
    int64_t parse_int() {
        skip_ws();
        size_t start = i_;
        bool neg = false;
        if (i_ < s_.size() && s_[i_] == '-') {
            neg = true;
            ++i_;
        }
        if (i_ >= s_.size() || s_[i_] < '0' || s_[i_] > '9') fail("Invalid integer in JSON");
        uint64_t acc = 0;
        while (i_ < s_.size() && s_[i_] >= '0' && s_[i_] <= '9') {
            uint64_t d = static_cast<uint64_t>(s_[i_++] - '0');
            if (acc > (UINT64_MAX - d) / 10) fail("Integer overflow in JSON");
            acc = acc * 10 + d;
        }
        if (i_ < s_.size() && (s_[i_] == '.' || s_[i_] == 'e' || s_[i_] == 'E')) {
            fail("Non-integer numeric literal disallowed in exact JSON: " + s_.substr(start, 16));
        }
        return neg ? -static_cast<int64_t>(acc) : static_cast<int64_t>(acc);
    }

public:
    explicit JsonParser(const std::string& s) : s_(s) {}

    JsonVal parse_val() {
        char c = peek();
        JsonVal v;
        if (c == '"') {
            v.type = JsonVal::Str;
            v.sval = parse_str();
            return v;
        }
        if (c == '{') {
            v.type = JsonVal::Obj;
            ++i_;
            if (peek() == '}') {
                ++i_;
                return v;
            }
            while (true) {
                std::string k = parse_str();
                if (peek() != ':') fail("Expected ':' in JSON object");
                ++i_;
                v.obj[k] = parse_val();
                char sep = peek();
                if (sep == '}') {
                    ++i_;
                    break;
                }
                if (sep != ',') fail("Expected ',' or '}' in JSON object");
                ++i_;
            }
            return v;
        }
        if (c == '[') {
            v.type = JsonVal::Arr;
            ++i_;
            if (peek() == ']') {
                ++i_;
                return v;
            }
            while (true) {
                v.arr.push_back(parse_val());
                char sep = peek();
                if (sep == ']') {
                    ++i_;
                    break;
                }
                if (sep != ',') fail("Expected ',' or ']' in JSON array");
                ++i_;
            }
            return v;
        }
        if (c == 't' && s_.compare(i_, 4, "true") == 0) {
            i_ += 4;
            v.type = JsonVal::Bool;
            v.bval = true;
            return v;
        }
        if (c == 'f' && s_.compare(i_, 5, "false") == 0) {
            i_ += 5;
            v.type = JsonVal::Bool;
            v.bval = false;
            return v;
        }
        if (c == 'n' && s_.compare(i_, 4, "null") == 0) {
            i_ += 4;
            v.type = JsonVal::Null;
            return v;
        }
        v.type = JsonVal::Int;
        v.ival = parse_int();
        return v;
    }

    void expect_eof() {
        skip_ws();
        if (i_ != s_.size()) fail("Trailing characters after JSON root");
    }
};

// ---------------------------------------------------------------------------
// Self-contained exact unsigned big integer (base 10^9, zero floats)
// ---------------------------------------------------------------------------
struct BigUInt {
    static constexpr uint32_t BASE = 1000000000U;
    std::vector<uint32_t> d; // little-endian limbs

    BigUInt() = default;
    explicit BigUInt(uint64_t x) {
        while (x > 0) {
            d.push_back(static_cast<uint32_t>(x % BASE));
            x /= BASE;
        }
    }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
    }
    bool is_zero() const { return d.empty(); }

    static int cmp(const BigUInt& a, const BigUInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    bool operator<(const BigUInt& o) const { return cmp(*this, o) < 0; }
    bool operator>(const BigUInt& o) const { return cmp(*this, o) > 0; }
    bool operator==(const BigUInt& o) const { return cmp(*this, o) == 0; }
    bool operator>=(const BigUInt& o) const { return cmp(*this, o) >= 0; }

    BigUInt operator+(const BigUInt& o) const {
        BigUInt r;
        size_t n = std::max(d.size(), o.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry;
            if (i < d.size()) s += d[i];
            if (i < o.d.size()) s += o.d[i];
            r.d[i] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        r.trim();
        return r;
    }

    BigUInt operator-(const BigUInt& o) const {
        if (*this < o) fail("BigUInt underflow");
        BigUInt r;
        r.d.resize(d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            int64_t diff = static_cast<int64_t>(d[i]) - borrow - (i < o.d.size() ? o.d[i] : 0);
            if (diff < 0) {
                diff += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.d[i] = static_cast<uint32_t>(diff);
        }
        r.trim();
        return r;
    }

    BigUInt operator*(const BigUInt& o) const {
        if (is_zero() || o.is_zero()) return BigUInt();
        BigUInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t idx = i + o.d.size();
            while (carry) {
                uint64_t cur = r.d[idx] + carry;
                r.d[idx] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++idx;
            }
        }
        r.trim();
        return r;
    }

    void mul_small_add(uint32_t m, uint32_t add) {
        uint64_t carry = add;
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(d[i]) * m + carry;
            d[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) d.push_back(static_cast<uint32_t>(carry));
        trim();
    }

    static BigUInt div_floor(const BigUInt& a, const BigUInt& b) {
        if (b.is_zero()) fail("BigUInt division by zero");
        if (a < b) return BigUInt();
        // Binary search per base-10^9 digit (fast and simple for ~200-limb numbers)
        BigUInt q, rem;
        q.d.assign(a.d.size(), 0);
        for (size_t i = a.d.size(); i-- > 0;) {
            if (!rem.is_zero()) rem.d.insert(rem.d.begin(), a.d[i]);
            else if (a.d[i] != 0) rem.d.push_back(a.d[i]);
            uint32_t lo = 0, hi = BASE - 1, best = 0;
            if (!(rem < b)) {
                while (lo <= hi) {
                    uint32_t mid = lo + (hi - lo) / 2;
                    BigUInt prod = b * BigUInt(mid);
                    int c = cmp(prod, rem);
                    if (c <= 0) {
                        best = mid;
                        lo = mid + 1;
                    } else {
                        if (mid == 0) break;
                        hi = mid - 1;
                    }
                }
                if (best > 0) {
                    rem = rem - (b * BigUInt(best));
                }
            }
            q.d[i] = best;
        }
        q.trim();
        return q;
    }

    static BigUInt pow_u32(BigUInt base, uint32_t exp) {
        BigUInt res(1);
        while (exp > 0) {
            if (exp & 1U) res = res * base;
            base = base * base;
            exp >>= 1U;
        }
        return res;
    }

    static BigUInt pow10(uint32_t exp) {
        return pow_u32(BigUInt(10), exp);
    }

    std::string to_dec() const {
        if (is_zero()) return "0";
        std::ostringstream oss;
        oss << d.back();
        for (size_t i = d.size() - 1; i-- > 0;) {
            oss << std::setw(9) << std::setfill('0') << d[i];
        }
        return oss.str();
    }
};

// ---------------------------------------------------------------------------
// Direct flat-array binary trie on bits 25 down to 2 (zero memoization!)
// ---------------------------------------------------------------------------
struct TrieNode {
    int ch[2] = {-1, -1};
    uint8_t port_mask = 0; // bit p set iff mask with (m & 3) == p present at leaf
};

std::vector<TrieNode> g_trie;
uint64_t g_counts[8][8];

void dfs_trie(int a, int b, int c, int bit) {
    if (bit == 1) {
        uint8_t pa = g_trie[a].port_mask;
        uint8_t pb = g_trie[b].port_mask;
        uint8_t pc = g_trie[c].port_mask;
        for (int x = 0; x < 4; ++x) {
            if (!((pa >> x) & 1)) continue;
            int xl = (x & 1) << 2;
            int xr = (x & 2) << 1;
            for (int y = 0; y < 4; ++y) {
                if (!((pb >> y) & 1)) continue;
                int yl = xl | ((y & 1) << 1);
                int yr = xr | (y & 2);
                for (int z = 0; z < 4; ++z) {
                    if (!((pc >> z) & 1)) continue;
                    int l = yl | (z & 1);
                    int r = yr | ((z & 2) >> 1);
                    ++g_counts[l][r];
                }
            }
        }
        return;
    }
    int a0 = g_trie[a].ch[0], a1 = g_trie[a].ch[1];
    int b0 = g_trie[b].ch[0], b1 = g_trie[b].ch[1];
    int c0 = g_trie[c].ch[0], c1 = g_trie[c].ch[1];
    int nb = bit - 1;
    if (a0 >= 0 && b0 >= 0 && c0 >= 0) dfs_trie(a0, b0, c0, nb);
    if (a1 >= 0 && b0 >= 0 && c0 >= 0) dfs_trie(a1, b0, c0, nb);
    if (a0 >= 0 && b1 >= 0 && c0 >= 0) dfs_trie(a0, b1, c0, nb);
    if (a0 >= 0 && b0 >= 0 && c1 >= 0) dfs_trie(a0, b0, c1, nb);
    if (a1 >= 0 && b1 >= 0 && c1 >= 0) dfs_trie(a1, b1, c1, nb);
}

// Explicit per-bit weight != 2 check for equal pairwise intersections on `nbits` bits
inline bool eq_inter_bits(uint32_t x, uint32_t y, uint32_t z, int nbits) {
    for (int b = 0; b < nbits; ++b) {
        int s = ((x >> b) & 1U) + ((y >> b) & 1U) + ((z >> b) & 1U);
        if (s == 2) return false;
    }
    return true;
}

inline bool is_subset_bits(uint32_t x, uint32_t y, int nbits) {
    for (int b = 0; b < nbits; ++b) {
        if (((x >> b) & 1U) && !((y >> b) & 1U)) return false;
    }
    return true;
}

struct HalfBox {
    uint32_t c5;
    int t1;
    int t2;
};

struct FullBox {
    HalfBox L;
    HalfBox R;
    uint64_t size;
};

uint32_t strip_port_bit(uint32_t c6, int del_bit) {
    if (del_bit == 1) {
        return (c6 & 1U) | ((c6 >> 2) << 1);
    }
    return c6 >> 1;
}

std::vector<uint32_t> read_u32_vec(const JsonVal& arr_val, const std::string& name) {
    const auto& arr = arr_val.as_arr(name);
    std::vector<uint32_t> out;
    out.reserve(arr.size());
    for (const auto& el : arr) {
        int64_t v = el.as_int(name + "[]");
        if (v < 0) fail("Negative integer in " + name);
        out.push_back(static_cast<uint32_t>(v));
    }
    return out;
}

} // namespace

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string path = (argc > 1) ? argv[1] : "cert_c49a_record.json";

    std::ifstream ifs(path);
    if (!ifs) fail("Cannot open certificate file: " + path);
    std::ostringstream ss;
    ss << ifs.rdbuf();
    std::string raw = ss.str();

    JsonParser parser(raw);
    JsonVal cert = parser.parse_val();
    parser.expect_eof();

    const JsonVal& b26 = cert.at("base_block_26");
    const JsonVal& cat_arr = cert.at("pendant_catalog");
    const JsonVal& boxes_arr = cert.at("extra_boxes");
    const JsonVal& cc = cert.at("claimed_counts");
    const JsonVal& cb = cert.at("claimed_bound");

    // -----------------------------------------------------------------------
    // 1. Independently expand B26 and verify B26 + J50 with direct trie
    // -----------------------------------------------------------------------
    auto X = read_u32_vec(b26.at("X"), "X");
    auto E1 = read_u32_vec(b26.at("E1"), "E1");
    auto E2 = read_u32_vec(b26.at("E2"), "E2");
    auto F1 = read_u32_vec(b26.at("F1"), "F1");
    auto F2 = read_u32_vec(b26.at("F2"), "F2");
    auto H = read_u32_vec(b26.at("H"), "H");

    std::vector<uint32_t> slots[2];
    for (uint32_t m : H) {
        if ((m & 1U) != 0U) slots[0].push_back(m >> 1);
        if ((m & 1U) != 1U) slots[1].push_back(m >> 1);
    }

    auto pack26 = [](uint32_t c, uint32_t h1, uint32_t h2) -> uint32_t {
        return c | (h1 << 6) | (h2 << 16);
    };

    std::vector<uint32_t> masks26;
    masks26.reserve(110000);
    for (uint32_t x : X) {
        for (uint32_t a : slots[x & 1U]) {
            for (uint32_t b : slots[(x >> 1) & 1U]) {
                masks26.push_back(pack26(x >> 2, a, b));
            }
        }
    }
    for (uint32_t x : E1) {
        for (uint32_t b : slots[(x >> 1) & 1U]) {
            masks26.push_back(pack26(x >> 2, 0, b));
        }
    }
    for (uint32_t x : E2) {
        for (uint32_t a : slots[x & 1U]) {
            masks26.push_back(pack26(x >> 2, a, 0));
        }
    }
    for (uint32_t c : F1) masks26.push_back(pack26(c, 1023U, 0U));
    for (uint32_t c : F2) masks26.push_back(pack26(c, 0U, 1023U));

    uint64_t claimed_b26_size = static_cast<uint64_t>(cc.at("b26_size").as_int("b26_size"));
    check_eq("B26 generated masks", static_cast<uint64_t>(masks26.size()), claimed_b26_size);

    std::vector<uint32_t> sorted_m26 = masks26;
    std::sort(sorted_m26.begin(), sorted_m26.end());
    for (size_t i = 0; i < sorted_m26.size(); ++i) {
        if (sorted_m26[i] >= (1U << 26)) fail("B26 mask out of 26-bit range");
        if (i > 0 && sorted_m26[i] == sorted_m26[i - 1]) fail("B26 contains duplicate mask");
    }
    check_eq("B26 distinct 26-bit masks", static_cast<uint64_t>(sorted_m26.size()), claimed_b26_size);

    std::array<uint64_t, 4> b26_ports = {0, 0, 0, 0}; // order 00, 01, 10, 11
    for (uint32_t m : masks26) {
        uint32_t l = m & 1U;
        uint32_t r = (m >> 1) & 1U;
        ++b26_ports[(l << 1) | r];
    }
    const auto& cb26p = cc.at("b26_ports").as_arr("b26_ports");
    for (int i = 0; i < 4; ++i) {
        if (b26_ports[i] != static_cast<uint64_t>(cb26p[i].as_int("b26_ports[i]"))) {
            fail("B26 port count mismatch");
        }
    }
    std::cout << "[PASS] B26 port counts (00,01,10,11): ["
              << b26_ports[0] << ", " << b26_ports[1] << ", "
              << b26_ports[2] << ", " << b26_ports[3] << "]\n";

    // Build flat-array trie on bits 25..2
    g_trie.clear();
    g_trie.reserve(300000);
    g_trie.push_back(TrieNode{});
    for (uint32_t m : masks26) {
        int cur = 0;
        for (int bit = 25; bit >= 2; --bit) {
            int b = (m >> bit) & 1U;
            if (g_trie[cur].ch[b] < 0) {
                g_trie[cur].ch[b] = static_cast<int>(g_trie.size());
                g_trie.push_back(TrieNode{});
            }
            cur = g_trie[cur].ch[b];
        }
        g_trie[cur].port_mask |= static_cast<uint8_t>(1U << (m & 3U));
    }
    for (int l = 0; l < 8; ++l)
        for (int r = 0; r < 8; ++r)
            g_counts[l][r] = 0;

    dfs_trie(0, 0, 0, 25);

    auto valid_pat = [](int p) -> bool {
        return p == 0 || p == 1 || p == 2 || p == 4 || p == 7;
    };
    uint64_t strong26 = 0;
    uint64_t ends[8] = {0}, starts[8] = {0};
    for (int l = 0; l < 8; ++l) {
        for (int r = 0; r < 8; ++r) {
            uint64_t cnt = g_counts[l][r];
            if (valid_pat(l) && valid_pat(r)) strong26 += cnt;
            if (valid_pat(l)) ends[r] += cnt;
            if (valid_pat(r)) starts[l] += cnt;
        }
    }
    check_eq("B26 nonconstant equal-intersection triples", strong26 - masks26.size(), uint64_t(0));

    uint64_t joined = 0;
    for (int t = 0; t < 8; ++t) joined += ends[t] * starts[7 ^ t];

    uint64_t j50_ports[4] = {
        b26_ports[0] * b26_ports[2] + b26_ports[1] * b26_ports[0],
        b26_ports[0] * b26_ports[3] + b26_ports[1] * b26_ports[1],
        b26_ports[2] * b26_ports[2] + b26_ports[3] * b26_ports[0],
        b26_ports[2] * b26_ports[3] + b26_ports[3] * b26_ports[1],
    };
    uint64_t j50_total = j50_ports[0] + j50_ports[1] + j50_ports[2] + j50_ports[3];
    const auto& cj50p = cc.at("j50_base_ports").as_arr("j50_base_ports");
    for (int i = 0; i < 4; ++i) {
        if (j50_ports[i] != static_cast<uint64_t>(cj50p[i].as_int("j50_base_ports[i]"))) {
            fail("J50 base port count mismatch");
        }
    }
    std::cout << "[PASS] J50 base port counts (00,01,10,11): ["
              << j50_ports[0] << ", " << j50_ports[1] << ", "
              << j50_ports[2] << ", " << j50_ports[3] << "]\n";
    check_eq("J50 base compatible pairs", j50_total, static_cast<uint64_t>(cc.at("j50_base_total").as_int("j50_base_total")));
    check_eq("J50 base nonconstant glued triples", joined - j50_total, uint64_t(0));

    // -----------------------------------------------------------------------
    // 2. Verify all K pendant families D[0..K-1] via explicit per-bit checks
    // -----------------------------------------------------------------------
    const auto& cat_vec = cat_arr.as_arr("pendant_catalog");
    int K = static_cast<int>(cat_vec.size());
    if (K < 4) fail("Pendant catalog too small");
    std::vector<std::vector<uint32_t>> D(K);
    for (int k = 0; k < K; ++k) {
        D[k] = read_u32_vec(cat_vec[k], "D[" + std::to_string(k) + "]");
        if (D[k].empty()) fail("Empty pendant family D[" + std::to_string(k) + "]");
        std::vector<uint32_t> tmp = D[k];
        std::sort(tmp.begin(), tmp.end());
        for (size_t i = 0; i < tmp.size(); ++i) {
            if (tmp[i] >= 1024U) fail("Pendant mask >= 1024");
            if (i > 0 && tmp[i] == tmp[i - 1]) fail("Duplicate mask in pendant family D[" + std::to_string(k) + "]");
        }
        // Exhaustive pairwise Sperner + triple 3-SF via explicit per-bit weight != 2
        for (size_t i = 0; i < D[k].size(); ++i) {
            for (size_t j = i + 1; j < D[k].size(); ++j) {
                if (is_subset_bits(D[k][i], D[k][j], 10) || is_subset_bits(D[k][j], D[k][i], 10)) {
                    fail("Sperner violation inside pendant family D[" + std::to_string(k) + "]");
                }
                for (size_t l = j + 1; l < D[k].size(); ++l) {
                    if (eq_inter_bits(D[k][i], D[k][j], D[k][l], 10)) {
                        fail("3-sunflower inside pendant family D[" + std::to_string(k) + "]");
                    }
                }
            }
        }
    }
    auto check_same_set = [](const std::string& nm, std::vector<uint32_t> a, std::vector<uint32_t> b) {
        std::sort(a.begin(), a.end());
        std::sort(b.begin(), b.end());
        if (a != b) fail(nm + " mismatch");
    };
    check_same_set("D[0] vs PF[0]", D[0], slots[0]);
    check_same_set("D[1] vs PF[1]", D[1], slots[1]);
    check_same_set("D[2] vs [0]", D[2], {0U});
    check_same_set("D[3] vs [1023]", D[3], {1023U});
    std::cout << "[PASS] All " << K << " pendant families verified distinct 10-bit strongly sunflower-free\n";

    // -----------------------------------------------------------------------
    // 3. Exact relation tables on D[0..K-1] via explicit per-bit tests
    // -----------------------------------------------------------------------
    std::vector<std::vector<uint8_t>> rel_sub(K, std::vector<uint8_t>(K, 0));
    std::vector<std::vector<uint8_t>> rel_sf2same(K, std::vector<uint8_t>(K, 0));
    std::vector<std::vector<std::vector<uint8_t>>> rel_sf3(
        K, std::vector<std::vector<uint8_t>>(K, std::vector<uint8_t>(K, 0)));

    for (int a = 0; a < K; ++a) {
        for (int b = 0; b < K; ++b) {
            bool hit = false;
            for (uint32_t x : D[a]) {
                for (uint32_t y : D[b]) {
                    if (is_subset_bits(x, y, 10)) {
                        hit = true;
                        break;
                    }
                }
                if (hit) break;
            }
            rel_sub[a][b] = hit ? 1 : 0;
        }
    }
    for (int a = 0; a < K; ++a) {
        for (int b = a; b < K; ++b) {
            // Collect unique (x|y, x&y) bit-patterns using explicit per-bit equivalence
            std::vector<std::pair<uint32_t, uint32_t>> pairs_any, pairs_diff;
            if (a == b) {
                for (size_t i = 0; i < D[a].size(); ++i) {
                    pairs_any.push_back({D[a][i], D[a][i]});
                    for (size_t j = i + 1; j < D[a].size(); ++j) {
                        uint32_t o = D[a][i] | D[a][j];
                        uint32_t an = D[a][i] & D[a][j];
                        pairs_any.push_back({o, an});
                        pairs_diff.push_back({o, an});
                    }
                }
            } else {
                for (uint32_t x : D[a]) {
                    for (uint32_t y : D[b]) {
                        pairs_any.push_back({x | y, x & y});
                    }
                }
            }
            std::sort(pairs_any.begin(), pairs_any.end());
            pairs_any.erase(std::unique(pairs_any.begin(), pairs_any.end()), pairs_any.end());
            std::sort(pairs_diff.begin(), pairs_diff.end());
            pairs_diff.erase(std::unique(pairs_diff.begin(), pairs_diff.end()), pairs_diff.end());

            for (int c = 0; c < K; ++c) {
                bool hit = false;
                for (auto [o, an] : pairs_any) {
                    for (uint32_t z : D[c]) {
                        if ((z & o) == an) {
                            hit = true;
                            break;
                        }
                    }
                    if (hit) break;
                }
                rel_sf3[a][b][c] = hit ? 1 : 0;
                rel_sf3[b][a][c] = hit ? 1 : 0;
                if (a == b) {
                    bool hd = false;
                    for (auto [o, an] : pairs_diff) {
                        for (uint32_t z : D[c]) {
                            if ((z & o) == an) {
                                hd = true;
                                break;
                            }
                        }
                        if (hd) break;
                    }
                    rel_sf2same[a][c] = hd ? 1 : 0;
                }
            }
        }
    }
    std::cout << "[PASS] Precomputed exact subset & 3-SF relation tables on K=" << K << " pendant families\n";

    // -----------------------------------------------------------------------
    // 4. Build base half-boxes L0, L1, R0, R1 and cross-check J50 size
    // -----------------------------------------------------------------------
    std::vector<HalfBox> b26_boxes;
    for (uint32_t x : X) b26_boxes.push_back({x >> 2, static_cast<int>(x & 1U), static_cast<int>((x >> 1) & 1U)});
    for (uint32_t x : E1) b26_boxes.push_back({x >> 2, 2, static_cast<int>((x >> 1) & 1U)});
    for (uint32_t x : E2) b26_boxes.push_back({x >> 2, static_cast<int>(x & 1U), 2});
    for (uint32_t c : F1) b26_boxes.push_back({c, 3, 2});
    for (uint32_t c : F2) b26_boxes.push_back({c, 2, 3});

    std::vector<HalfBox> L0, L1, R0, R1;
    uint64_t sL0 = 0, sL1 = 0, sR0 = 0, sR1 = 0;
    for (const auto& bx : b26_boxes) {
        uint64_t sz = static_cast<uint64_t>(D[bx.t1].size()) * D[bx.t2].size();
        if (((bx.c5 >> 1) & 1U) == 0U) {
            L0.push_back({strip_port_bit(bx.c5, 1), bx.t1, bx.t2});
            sL0 += sz;
        } else {
            L1.push_back({strip_port_bit(bx.c5, 1), bx.t1, bx.t2});
            sL1 += sz;
        }
        if ((bx.c5 & 1U) == 0U) {
            R0.push_back({strip_port_bit(bx.c5, 0), bx.t1, bx.t2});
            sR0 += sz;
        } else {
            R1.push_back({strip_port_bit(bx.c5, 0), bx.t1, bx.t2});
            sR1 += sz;
        }
    }
    check_eq("Box decomposition J50 size check", sL0 * sR1 + sL1 * sR0, j50_total);

    auto half_sub = [&](const HalfBox& A, const HalfBox& B) -> bool {
        return is_subset_bits(A.c5, B.c5, 5) && rel_sub[A.t1][B.t1] && rel_sub[A.t2][B.t2];
    };
    auto half_sf3_distinct = [&](const HalfBox& A, const HalfBox& B, const HalfBox& C) -> bool {
        return eq_inter_bits(A.c5, B.c5, C.c5, 5) &&
               rel_sf3[A.t1][B.t1][C.t1] && rel_sf3[A.t2][B.t2][C.t2];
    };
    auto half_sf2_same = [&](const HalfBox& A, const HalfBox& C) -> bool {
        if (!eq_inter_bits(A.c5, A.c5, C.c5, 5)) return false;
        return (rel_sf2same[A.t1][C.t1] && rel_sf3[A.t2][A.t2][C.t2]) ||
               (rel_sf3[A.t1][A.t1][C.t1] && rel_sf2same[A.t2][C.t2]);
    };

    struct HalfSig {
        bool sub0 = false, sup0 = false, sub1 = false, sup1 = false;
        bool sf00 = false, sf11 = false, sf01 = false, ee0 = false, ee1 = false;
    };
    auto compute_sig = [&](const HalfBox& h, const std::vector<HalfBox>& B0, const std::vector<HalfBox>& B1) -> HalfSig {
        HalfSig s;
        for (size_t i = 0; i < B0.size(); ++i) {
            if (half_sub(h, B0[i])) s.sub0 = true;
            if (half_sub(B0[i], h)) s.sup0 = true;
            if (!s.sf00 && half_sf2_same(B0[i], h)) s.sf00 = true;
            if (!s.ee0 && half_sf2_same(h, B0[i])) s.ee0 = true;
            if (!s.sf00) {
                for (size_t j = i + 1; j < B0.size(); ++j) {
                    if (half_sf3_distinct(B0[i], B0[j], h)) {
                        s.sf00 = true;
                        break;
                    }
                }
            }
        }
        for (size_t i = 0; i < B1.size(); ++i) {
            if (half_sub(h, B1[i])) s.sub1 = true;
            if (half_sub(B1[i], h)) s.sup1 = true;
            if (!s.sf11 && half_sf2_same(B1[i], h)) s.sf11 = true;
            if (!s.ee1 && half_sf2_same(h, B1[i])) s.ee1 = true;
            if (!s.sf11) {
                for (size_t j = i + 1; j < B1.size(); ++j) {
                    if (half_sf3_distinct(B1[i], B1[j], h)) {
                        s.sf11 = true;
                        break;
                    }
                }
            }
        }
        for (const auto& u : B0) {
            if (s.sf01) break;
            for (const auto& v : B1) {
                if (half_sf3_distinct(u, v, h)) {
                    s.sf01 = true;
                    break;
                }
            }
        }
        return s;
    };
    auto pair_hits_base = [&](const HalfBox& A, const HalfBox& B, const std::vector<HalfBox>& Base) -> bool {
        for (const auto& u : Base) {
            if (half_sf3_distinct(A, B, u)) return true;
        }
        return false;
    };
    auto two_same_one_other = [&](const FullBox& A, const FullBox& B) -> bool {
        if (!eq_inter_bits(A.L.c5, A.L.c5, B.L.c5, 5) || !eq_inter_bits(A.R.c5, A.R.c5, B.R.c5, 5)) {
            return false;
        }
        bool L_any = rel_sf3[A.L.t1][A.L.t1][B.L.t1] && rel_sf3[A.L.t2][A.L.t2][B.L.t2];
        bool R_any = rel_sf3[A.R.t1][A.R.t1][B.R.t1] && rel_sf3[A.R.t2][A.R.t2][B.R.t2];
        if (!(L_any && R_any)) return false;
        bool L_diff = half_sf2_same(A.L, B.L);
        bool R_diff = half_sf2_same(A.R, B.R);
        return L_diff || R_diff;
    };

    // -----------------------------------------------------------------------
    // 5. Verify all M extra boxes (single, pair, triple)
    // -----------------------------------------------------------------------
    const auto& bvec = boxes_arr.as_arr("extra_boxes");
    size_t M = bvec.size();
    check_eq("Extra box count", static_cast<uint64_t>(M), static_cast<uint64_t>(cc.at("added_box_count").as_int("added_box_count")));

    std::vector<FullBox> boxes;
    boxes.reserve(M);
    uint64_t added_ports[4] = {0, 0, 0, 0};

    for (size_t idx = 0; idx < M; ++idx) {
        const auto& bx = bvec[idx];
        int64_t cL = bx.at("cL").as_int("cL");
        int64_t a1 = bx.at("a1").as_int("a1");
        int64_t a2 = bx.at("a2").as_int("a2");
        int64_t cR = bx.at("cR").as_int("cR");
        int64_t b1 = bx.at("b1").as_int("b1");
        int64_t b2 = bx.at("b2").as_int("b2");
        int64_t claimed_sz = bx.at("size").as_int("size");
        const std::string& claimed_port = bx.at("port").as_str("port");

        if (cL < 0 || cL >= 32 || cR < 0 || cR >= 32) fail("Box core mask out of range");
        if (a1 < 0 || a1 >= K || a2 < 0 || a2 >= K || b1 < 0 || b1 >= K || b2 < 0 || b2 >= K) {
            fail("Box pendant index out of range");
        }
        uint64_t sz = static_cast<uint64_t>(D[a1].size()) * D[a2].size() * D[b1].size() * D[b2].size();
        if (static_cast<int64_t>(sz) != claimed_sz) fail("Box size mismatch at index " + std::to_string(idx));
        int port = static_cast<int>(((cL & 1) << 1) | (cR & 1));
        std::string port_str;
        port_str.push_back(static_cast<char>('0' + (port >> 1)));
        port_str.push_back(static_cast<char>('0' + (port & 1)));
        if (port_str != claimed_port) fail("Box port mismatch at index " + std::to_string(idx));
        added_ports[port] += sz;

        FullBox fb{{static_cast<uint32_t>(cL), static_cast<int>(a1), static_cast<int>(a2)},
                   {static_cast<uint32_t>(cR), static_cast<int>(b1), static_cast<int>(b2)},
                   sz};
        boxes.push_back(fb);

        HalfSig sL = compute_sig(fb.L, L0, L1);
        HalfSig sR = compute_sig(fb.R, R0, R1);
        if ((sL.sub0 && sR.sub1) || (sL.sub1 && sR.sub0)) fail("Box Q_i <= J50 violation");
        if ((sL.sup0 && sR.sup1) || (sL.sup1 && sR.sup0)) fail("Box J50 <= Q_i violation");
        if ((sL.sf00 && (sR.sup1 || sR.sf11)) || ((sL.sup0 || sL.sf00) && sR.sf11)) fail("(J50,J50,Q_i) L0xR1 violation");
        if ((sL.sf11 && (sR.sup0 || sR.sf00)) || ((sL.sup1 || sL.sf11) && sR.sf00)) fail("(J50,J50,Q_i) L1xR0 violation");
        if (sL.sf01 && sR.sf01) fail("(J50,J50,Q_i) cross-branch violation");
        if ((sL.sub0 && sR.ee1) || (sL.sub1 && sR.ee0) ||
            (sL.ee0 && sR.sub1) || (sL.ee1 && sR.sub0) ||
            (sL.ee0 && sR.ee1) || (sL.ee1 && sR.ee0)) {
            fail("(J50,Q_i,Q_i) self-triple violation");
        }
    }
    std::cout << "[PASS] All " << M << " boxes verified disjoint/Sperner with J50, (J50,J50,Q_i)=0, (J50,Q_i,Q_i)=0\n";

    uint64_t pair_checks = 0;
    for (size_t i = 0; i < M; ++i) {
        for (size_t j = i + 1; j < M; ++j) {
            ++pair_checks;
            if (half_sub(boxes[i].L, boxes[j].L) && half_sub(boxes[i].R, boxes[j].R)) fail("Q_i <= Q_j violation");
            if (half_sub(boxes[j].L, boxes[i].L) && half_sub(boxes[j].R, boxes[i].R)) fail("Q_j <= Q_i violation");
            if (pair_hits_base(boxes[i].L, boxes[j].L, L0) && pair_hits_base(boxes[i].R, boxes[j].R, R1)) fail("(J50,Q_i,Q_j) L0xR1 violation");
            if (pair_hits_base(boxes[i].L, boxes[j].L, L1) && pair_hits_base(boxes[i].R, boxes[j].R, R0)) fail("(J50,Q_i,Q_j) L1xR0 violation");
            if (two_same_one_other(boxes[i], boxes[j])) fail("(Q_i,Q_i,Q_j) violation");
            if (two_same_one_other(boxes[j], boxes[i])) fail("(Q_j,Q_j,Q_i) violation");
        }
    }
    std::cout << "[PASS] All " << pair_checks << " box pairs verified Sperner/disjoint, (J50,Q_i,Q_j)=0, (Q_i,Q_i,Q_j)=0\n";

    uint64_t triple_checks = 0;
    for (size_t i = 0; i < M; ++i) {
        for (size_t j = i + 1; j < M; ++j) {
            for (size_t k = j + 1; k < M; ++k) {
                ++triple_checks;
                if (half_sf3_distinct(boxes[i].L, boxes[j].L, boxes[k].L) &&
                    half_sf3_distinct(boxes[i].R, boxes[j].R, boxes[k].R)) {
                    fail("(Q_i,Q_j,Q_k) 3-sunflower violation");
                }
            }
        }
    }
    std::cout << "[PASS] All " << triple_checks << " distinct box triples verified (Q_i,Q_j,Q_k)=0\n";

    // -----------------------------------------------------------------------
    // 6. Exact port counts, radical bound, and finite matrix-squaring proof
    // -----------------------------------------------------------------------
    const auto& cap = cc.at("added_ports").as_arr("added_ports");
    const auto& ctp = cc.at("total_ports").as_arr("total_ports");
    uint64_t total_ports[4];
    for (int i = 0; i < 4; ++i) {
        if (added_ports[i] != static_cast<uint64_t>(cap[i].as_int("added_ports[i]"))) fail("Added port mismatch");
        total_ports[i] = j50_ports[i] + added_ports[i];
        if (total_ports[i] != static_cast<uint64_t>(ctp[i].as_int("total_ports[i]"))) fail("Total port mismatch");
    }
    uint64_t added_total = added_ports[0] + added_ports[1] + added_ports[2] + added_ports[3];
    uint64_t total_sets = total_ports[0] + total_ports[1] + total_ports[2] + total_ports[3];
    std::cout << "[PASS] Added port counts (00,01,10,11): ["
              << added_ports[0] << ", " << added_ports[1] << ", "
              << added_ports[2] << ", " << added_ports[3] << "]\n";
    check_eq("Added total sets", added_total, static_cast<uint64_t>(cc.at("added_total").as_int("added_total")));
    std::cout << "[PASS] B50 total port counts (00,01,10,11): ["
              << total_ports[0] << ", " << total_ports[1] << ", "
              << total_ports[2] << ", " << total_ports[3] << "]\n";
    check_eq("B50 total sets", total_sets, static_cast<uint64_t>(cc.at("total_sets").as_int("total_sets")));

    uint64_t N00 = total_ports[0], N01 = total_ports[1], N10 = total_ports[2], N11 = total_ports[3];
    if (((N01 + N10) & 1ULL) != 0ULL) fail("N01 + N10 not even");
    uint64_t rad_a = (N01 + N10) / 2;
    uint64_t half_diff = (N01 >= N10) ? (N01 - N10) / 2 : (N10 - N01) / 2;
    BigUInt rad_d_big = BigUInt(half_diff) * BigUInt(half_diff) + BigUInt(N00) * BigUInt(N11);
    BigUInt claimed_rad_d(static_cast<uint64_t>(cb.at("radical_d").as_int("radical_d")));
    check_eq("Radical integer part a = (N01+N10)/2", rad_a, static_cast<uint64_t>(cb.at("radical_a").as_int("radical_a")));
    check_eq("Radicand d = ((N01-N10)/2)^2 + N00*N11", rad_d_big.to_dec(), claimed_rad_d.to_dec());

    int64_t p_i64 = cb.at("q_numerator").as_int("q_numerator");
    int64_t d_i64 = cb.at("q_denominator").as_int("q_denominator");
    if (p_i64 <= 0 || d_i64 <= 0) fail("Invalid rational q = p/d");
    BigUInt p_big(static_cast<uint64_t>(p_i64));
    BigUInt d_big(static_cast<uint64_t>(d_i64));

    // Strictly beats live record FultzC492026 = 1570435863839853 / 10^15
    bool beats_fultz = (p_big * BigUInt::pow10(15)) > (BigUInt(1570435863839853ULL) * d_big);
    check_eq("Strictly exceeds FultzC492026 (1.570435863839853)", beats_fultz ? 1 : 0, 1);

    BigUInt p48 = BigUInt::pow_u32(p_big, 48);
    BigUInt d48 = BigUInt::pow_u32(d_big, 48);
    BigUInt ad48 = BigUInt(rad_a) * d48;
    bool rad_ok = false;
    if (p48 > ad48) {
        BigUInt lhs = p48 - ad48;
        BigUInt d96 = d48 * d48;
        rad_ok = (lhs * lhs) < (rad_d_big * d96);
    }
    check_eq("Exact algebraic inequality q^48 < a + sqrt(d)", rad_ok ? 1 : 0, 1);

    uint32_t scale_exp = static_cast<uint32_t>(cb.at("finite_chain_scale_exp").as_int("finite_chain_scale_exp"));
    uint32_t squarings = static_cast<uint32_t>(cb.at("finite_chain_squarings").as_int("finite_chain_squarings"));
    BigUInt scale = BigUInt::pow10(scale_exp);
    BigUInt scale_d48 = scale * d48;

    BigUInt a = BigUInt::div_floor(BigUInt(N01) * scale_d48, p48);
    BigUInt b = BigUInt::div_floor(BigUInt(N00) * scale_d48, p48);
    BigUInt c = BigUInt::div_floor(BigUInt(N11) * scale_d48, p48);
    BigUInt e = BigUInt::div_floor(BigUInt(N10) * scale_d48, p48);
    for (uint32_t s = 0; s < squarings; ++s) {
        BigUInt bc = b * c;
        BigUInt ae = a + e;
        BigUInt na = BigUInt::div_floor(a * a + bc, scale);
        BigUInt nb = BigUInt::div_floor(b * ae, scale);
        BigUInt nc = BigUInt::div_floor(c * ae, scale);
        BigUInt ne = BigUInt::div_floor(bc + e * e, scale);
        a = std::move(na);
        b = std::move(nb);
        c = std::move(nc);
        e = std::move(ne);
    }
    uint64_t dim = 48ULL * (1ULL << squarings) + 2ULL;
    check_eq("Finite chain dimension 48*2^s + 2", dim, static_cast<uint64_t>(cb.at("finite_chain_dimension").as_int("finite_chain_dimension")));
    BigUInt total_entry = a + b + c + e;
    bool finite_ok = (BigUInt(100) * total_entry * d_big * d_big) > (BigUInt(109) * scale * p_big * p_big);
    check_eq("Finite chain size > (109/100) * q^n", finite_ok ? 1 : 0, 1);

    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    std::cout << "ALL CHECKS PASSED IN " << std::fixed << std::setprecision(3) << (ms / 1000.0)
              << "s! Certified C_49 > " << cb.at("q_decimal").as_str("q_decimal") << "\n";
    return 0;
}
