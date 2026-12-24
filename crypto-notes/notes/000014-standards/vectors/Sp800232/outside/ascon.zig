// Usage: zig run ascon.zig 2> ../zig.vec (Zig 0.17.1)
// Writes vectors by Zig's standard library, on inputs from its default generator (Xoshiro256): the permutation
// with 1 to 12 rounds, and the hash functions.
const std = @import("std");
const print = std.debug.print;
const ascon = std.crypto.hash.ascon;

pub fn main() void {
    var prng = std.Random.DefaultPrng.init(232);
    const rng = prng.random();
    inline for (1..13) |rounds| {
        var words: [5]u64 = undefined;
        for (&words) |*w| w.* = rng.int(u64);
        var s = std.crypto.core.Ascon(.little).initFromWords(words);
        s.permuteR(rounds);
        print("Ascon-p {d}", .{rounds});
        for (words) |w| print(" {d}", .{w});
        print(" =>", .{});
        for (0..5) |i| print(" {d}", .{std.mem.readInt(u64, s.asBytes()[8 * i ..][0..8], .little)});
        print("\n", .{});
    }
    for (0..40) |_| {
        var bytes: [316]u8 = undefined;
        var out: [80]u8 = undefined;
        rng.bytes(&bytes);
        const m = bytes[0..][0..rng.uintAtMost(usize, 60)];
        const z = bytes[60..][0..if (rng.boolean()) rng.uintAtMost(usize, 20) else 256];
        const o = out[0 .. 1 + rng.uintAtMost(usize, 79)];
        ascon.AsconHash256.hash(m, out[0..32], .{});
        print("Ascon-Hash256 x{x} {d} => x{x}\n", .{ m, 8 * m.len, out[0..32] });
        ascon.AsconXof128.hash(m, o, .{});
        print("Ascon-XOF128 x{x} {d} {d} => x{x}\n", .{ m, 8 * m.len, 8 * o.len, o });
        ascon.AsconCxof128.hash(m, o, .{ .custom = z });
        print("Ascon-CXOF128 x{x} {d} {d} x{x} {d} => x{x}\n", .{ m, 8 * m.len, 8 * o.len, z, 8 * z.len, o });
    }
}
