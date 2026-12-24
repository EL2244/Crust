// Usage: zig run aegis.zig 2> ../zig.vec (Zig 0.17.1)
// Writes vectors on pseudorandom inputs by Zig's standard library, whose AEGIS-128L and AEGIS-256 are the parallel
// modes of degree 1. The generator is xoshiro256++.
const std = @import("std");
const print = std.debug.print;

pub fn main() void {
    var prng = std.Random.DefaultPrng.init(10032);
    const rng = prng.random();
    inline for (.{ .{ "128L", 32, 1 }, .{ "256", 33, 1 }, .{ "128X2", 34, 2 }, .{ "128X4", 35, 4 }, .{ "256X2", 36, 2 }, .{ "256X4", 37, 4 } }) |v| {
        inline for (.{ .{ "", "_128", 0 }, .{ "_256", "", 100 } }) |t| {
            const Aead = @field(std.crypto.aead.aegis, "Aegis" ++ v[0] ++ t[0]);
            const Mac = @field(std.crypto.auth.aegis, "Aegis" ++ v[0] ++ "Mac" ++ t[1]);
            for (0..4) |_| {
                var bytes: [1024]u8 = undefined;
                var c: [400]u8 = undefined;
                var tag: [Aead.tag_length]u8 = undefined;
                rng.bytes(&bytes);
                const k = bytes[0..Aead.key_length];
                const n = bytes[32..][0..Aead.nonce_length];
                const m = bytes[64..][0..rng.uintAtMost(usize, 3 * Aead.block_length)];
                const a = bytes[512..][0..rng.uintAtMost(usize, 3 * Aead.block_length)];
                Aead.encrypt(c[0..m.len], &tag, m, a, n.*, k.*);
                print("aead-encrypt {d} x{x} x{x} x{x} x{x} => x{x}{x}\n", .{ v[1] + t[2], k, n, m, a, c[0..m.len], tag });
                print("aegis-Decrypt {d} {d} {d} x{x} x{x} x{x} x{x} x{x} => x{x}\n", .{ 8 * k.len, v[2], 8 * tag.len, c[0..m.len], tag, a, k, n, m });
                Mac.createWithNonce(&tag, a, k, n);
                print("aegis-Mac {d} {d} {d} x{x} x{x} x{x} => x{x}\n", .{ 8 * k.len, v[2], 8 * tag.len, a, k, n, tag });
            }
        }
    }
}
