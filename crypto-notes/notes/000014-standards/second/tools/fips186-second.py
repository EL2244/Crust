#!/usr/bin/env python3
"""fips186-second.py > ../vectors/Fips186Second/text.vec: tables and examples of the text, and the ends of each domain."""
b = lambda v, n: f"b{v:0{n}b}"
print("# B.5, the example, and B.3.3, the sequence of D")
print("jacobi 5 3439601197 => -1\njacobi 2 5 => -1\njacobi 0 1 => 1\njacobi -7 3 => -1")
print("discriminant 3 => 5\ndiscriminant 5 => 5\ndiscriminant 7 => 5\ndiscriminant 11 => -11\ndiscriminant 19 => -7\ndiscriminant 21 => -7")
print("# B.3.3 calls the primes 5 and 11 composite")
print("lucas 1 => 0\nlucas 3 => 1\nlucas 5 => 0\nlucas 7 => 1\nlucas 9 => 0\nlucas 11 => 0\nlucas 13 => 1")
print("millerRabin 3 0 2 => 1\nmillerRabin 5 1 0 1 4 7 3 => 1\nmillerRabin 9 1 3 => 0 3\nmillerRabin 15 1 4 => 0 3\nmillerRabin 15 1 7 => 0 3\nmillerRabin 21 1 2 => 0 3\nmillerRabin 35 1 2 => 0 fail")
print("method 1000 0 0 0 997 => 1\nmethod 1000 0 0 0 994009 => 0\nmethod 1000 0 0 0 1018081 => 1\nmethod 0 0 0 0 9 => 1\nmethod 0 1 0 1 9 => 0")
print("trialDivision 0 => 1\ntrialDivision 1 => 1\ntrialDivision 4 => 0\nperfectSquare 1 => 1\nperfectSquare 2 => 0")
print("# B.8 marks the primes of the factor base\nsieve 5 0 10 1 => b10111110111")
print("tableB1 => 1024 140 100 32 4 112 38 5 1536 170 100 27 3 128 41 4 2048 200 100 22 2 144 44 4")
for L, row in (1024, (140, 1007, 1004, 494)), (1535, (140, 1007, 1004, 494)), (1536, (170, 1518, 1515, 750)), \
        (2047, (170, 1518, 1515, 750)), (2048, (200, 2030, 2027, 1005)), (8192, (200, 2030, 2027, 1005)):
    least, probable, reduced, provable = row
    print(f"tableA1 {L} 0 => {least} {probable} {provable}\ntableA1 {L} 3 => {least} {reduced} {provable}")
    for N1, N2, ok in (1, 1, 1), (1, least, 0), (least + 1, 1, 1), (least, least + 1, 0), (least + 1, least + 1, 1), \
            (least + 1, provable - least - 1, 1), (least + 1, provable - least, 0), (0, 1, 0), (1, 0, 0), (2, 1, 0):
        print(f"acceptable {L} {N1} {N2} => {ok}")
print("acceptable 1023 1 1 => 0")
print("# Footnote 9 admits 1519 bits for nlen = 3072, and B.10 admits 495 and 1006\nsizes 1536 1518 => b100010\nsizes 1536 1519 => b000010\nsizes 1024 495 => b111110\nsizes 2048 1006 => b111110")
print("tableA2 => 224 224 224 256 288 352 384 384 384 521 521 521 255 252 252 448 446 446")
for n, s in (223, "fail"), (224, 112), (255, 112), (256, 128), (383, 128), (384, 192), (511, 192), (512, 256), (571, 256):
    print(f"strength {n} => {s}")
print("# Table A.2 against A.4.1: the order of W-25519 has 253 bits")
print(f"keyByReduction 2 64 {b(5, 287)} => fail\nkeyByReduction 5 64 {b(0, 252)} => fail\nkeyByReduction 0 64 {b(0, 300)} => fail")
print(f"keyByReduction 2 64 fail => fail\nkeyByRejection 2 fail => fail\nkeyByRejection 2 {b(2**256 - 1, 256)} => fail\nkeyByRejection 0 {b(0, 192)} => fail")
G = (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296, 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)
print(f"keyByReduction 2 64 {b(0, 288)} => 1 {G[0]} {G[1]}\nkeyByReduction 2 65 {b(0, 352)} => 1 {G[0]} {G[1]}")
print(f"secretByReduction {2**224 - 1} 64 fail => fail\nsecretByRejection {2**224 - 1} fail => fail")
print("byReduction b1111 16 0 1 => fail\nbyReduction b1111 9 0 1 => 8\nbyReduction b1 2 0 1 => 1\nbyDiscarding b1 2 => fail\nbyDiscarding b00 2 => 1")
for nlen, ok in (2046, 0), (2047, 0), (2048, 1), (2049, 0), (2050, 1):
    print(f"getSeed {nlen} 2 b0101 => {'b0101' if ok else 'fail'}")
seed = "101 256 " + b(0, 224)
for L, e, s in (1023, 65537, 112), (1024, 65535, 112), (1024, 65538, 112), (1024, 2**256 + 1, 112), (1024, 65537, 113):
    print(f"provable 2 256 {b(0, 224)} {L} {e} {s} => fail\nprovableWithConditions 2 256 {b(0, 224)} {L} {e} {s} 141 141 141 141 => fail")
    X = f"1 {2**L - 2**(L - 3)}"
    print(f"probableWithProvable 2 256 {b(0, 224)} {L} {e} {s} 0 0 141 141 141 141 1 {X} 1 {X} => fail")
    if s == 112:
        print(f"probable {L} {e} 0 0 1 1 {2**L - 1} 4 1 {2**L - 2**(L - 2)} 4 => fail")
        r = 2**140 + 1
        print(f"probableWithProbable {L} {e} 0 0 141 141 141 141 1 {r} {r + 2} 1 {r} {r + 2} {X} 1 {X} => fail")
print(f"provable {seed} 1024 65537 112 => fail\nprovableWithConditions 2 256 {b(0, 224)} 1024 65537 112 140 141 141 141 => fail")
print("# A.1.3, 4.3 can leave the interval of A.1.1\ncandidate 12 1 4095 4 => 4097")
print("privateExponent 4 3 11 23 => 37\nprivateExponent 6 3 11 23 => fail\nprivateExponent 1 5 11 23 => fail")
print("# 5.4 (h)")
T = "3031300d060960864801650304020105000420" + "ab" * 32
for pad, ok in ("0001" + "ff" * 8 + "00", 1), ("0001" + "ff" * 7 + "00", 0), ("0001" + "ff" * 7 + "fe00", 0), ("0002" + "ff" * 8 + "00", 0), ("", 0):
    print(f"extract 2 1 x{pad}{T} => x{'ab' * 32} x{pad} {ok}")
print(f"extract 2 2 x{T} => fail\nextract 2 1 x{T}00 => fail\nextract 2 1 x{T[2:]} => fail\nextract 2 1 x00 => fail")
print("extract 2 1 x302f300b06096086480165030402010420" + "ab" * 32 + " => fail")
print("# 7.3")
for name, size, p in ("Ed25519", 32, 2**255 - 19), ("Ed448", 57, 2**448 - 2**224 - 1):
    x = lambda v: "x" + v.to_bytes(size, "little").hex()
    top = 2**(8 * size - 1)
    print(f"{name}-decode x {x(1)} => 0 1 {x(1)}\n{name}-decode x {x(top + 1)} => fail\n{name}-decode x {x(p + 1)} => fail")
    print(f"{name}-decode x {x(p - 1)} => 0 {p - 1} {x(p - 1)}\n{name}-decode x {x(p)} => fail\n{name}-decode x {x(2)} => fail\n{name}-key x fail => fail")
    # R has order 2 and the key is the identity, so only the equation with the cofactor holds.
    print(f"{name}-verify x {x(1)} x {x(p - 1)}{x(0)[1:]} => b10\n{name}-verify x {x(1)} b101 {x(1)}{x(0)[1:]} => b11")
