/* Written by code/reference/constants.py. */
#if CURVE == 384
/* the mask of: FR_B is not a square */
#define FR_FLIP 0x0
/* -Z */
#define SSWU_MINUS_Z 12
/* 0 */
static const fe ZERO = FE(0x0, 0x0, 0x0, 0x0, 0x0, 0x0);
/* 1 */
static const fe ONE = FE(0x1, 0x0, 0x0, 0x0, 0x0, 0x0);
/* 3 */
static const fe THREE = FE(0x3, 0x0, 0x0, 0x0, 0x0, 0x0);
/* b */
static const fe B = FE(0x2a85c8edd3ec2aef, 0xc656398d8a2ed19d, 0x314088f5013875a, 0x181d9c6efe814112, 0x988e056be3f82d19, 0xb3312fa7e23ee7e4);
/* SQRT((4 - b^2) / 3) */
static const fe ETA = FE(0x3a6e669528b03980, 0xbc1a8af8d6e628f7, 0xc8580f0bc2be6538, 0xaef1f011e2738edc, 0x7bf29387008baacd, 0x845ccca4518b017c);
/* (b - ETA) / 2 */
static const fe X0 = FE(0xf80bb12cd59df8b7, 0x851dd749d9a45452, 0x9d5dfcc1c6aa9110, 0xb495d62e8e06d91a, 0xe4db8f271b64125, 0x976a3181c859f334);
/* X0 + ETA */
static const fe X1 = FE(0x327a17c0fe4e3238, 0x41386243b08a7d4a, 0x65b60bcd8968f64a, 0x6387c640707a67f7, 0x8a404c797241ebf3, 0x1bc6fe2619e4f4b0);
/* -Z, for Z = -12 */
static const fe SSWU_C1 = FE(0xc, 0x0, 0x0, 0x0, 0x0, 0x0);
/* SQRT(-Z) */
static const fe SSWU_C2 = FE(0x14e2ec69f5a626b3, 0x3c0de1f8a80f7e19, 0x1f872fcb9ccb80c5, 0x7f98e383d68b5387, 0x71f0500e83da2fdd, 0x2accb4a656b0249c);
/* b / 12 */
static const fe FR_B = FE(0x18e07b6a11a90393, 0x50872f758b83e6cd, 0x2aec560bf156f5f1, 0xc20277b3ea8ac56c, 0xcb68073a854ae6c, 0xf9996ea352da9353);
/* 12 / b */
static const fe FR_BINV = FE(0x49bab302c076fdaf, 0x6505c9e57c75c945, 0xb907935559fb2ef4, 0xc89429ca74e53f88, 0xffd5078096ee9f79, 0x6f7f55cc600614b0);
/* -432 / b^2 */
static const fe FR_K = FE(0xe1846675c7224837, 0x95e80435a5f744f6, 0xdfe6fc52009540ab, 0x80643c1406d0ca10, 0xf48dcdee14151ddb, 0x9d1e655f868f02ff);
/* SQRT(2) */
static const fe SQRT2 = FE(0xa327717821c98efb, 0x1354f9802677568a, 0x10ecf78879b99d71, 0x426da013408406c4, 0x4da354c3d9a24626, 0x83da5b0a808954ec);
/* w / FR_B, for w = (FR_B^2)^((p + 1) / 8) */
static const fe FR_KP = FE(0x7f4b2e64e0124a1f, 0x8c78d6c0a682ead1, 0x6020b66cae99971, 0xac3cfc8313ed6702, 0xa16e7f81b6e70119, 0x95a69e1b1274addd);
/* SQRT2 FR_KP */
static const fe FR_KM = FE(0x429bae233259d084, 0x27fdba14890eea97, 0xd3fc56dea91fd3fb, 0xadfbdb65694e4642, 0x3414234a097e529, 0x46d996887c1b21b9);
/* 1 - FA_H1 FA_H2 */
static const fe FA_H0 = FE(0x3db03a309604a27d, 0xf737286a6f1f65c2, 0x926ed9160babd036, 0x43d5cd8c65cd5865, 0x3213839c2b6efae, 0x5b518a082af8607c);
/* (3 X0^2 - 3) / ETA^2 */
static const fe FA_H1 = FE(0x65313679028c4da0, 0x3faa658c645dd87f, 0x88985ac6230e2fda, 0xf76ac26252d2d9f7, 0x9d39ed5f4046788, 0xc67f486fdb665292);
/* 3 X0 / ETA */
static const fe FA_H2 = FE(0x9acec987fd73b25c, 0xc0559a729ba22780, 0x7767a539dcf1d024, 0x8953d9dad2d2608, 0xf62c612a0bfb9877, 0x3980b7902499ad6d);
/* ETA^3 */
static const fe FA_ETA3 = FE(0x59b4c5120cab9896, 0x77131fa38256e3cb, 0x991c04d8de700741, 0xb98d67a1e642f1ff, 0x5750d7ebafe930fb, 0x4fa446a49c64ae2a);
/* X0 / ETA */
static const fe FA_X0 = FE(0x88ef9882a9d13b74, 0x9571de2633e0b7d5, 0x7d228c689efb4561, 0x5831bf348f0f0cad, 0xfcb975b8aea932d2, 0x132ae7dab6dde479);
/* X1 / gamma^2, for gamma = 2 sign w and sign = -1 if FR_FLIP, else 1 */
static const fe FA_X1 = FE(0x7e2e36d36638042b, 0x61010c4d1377cae7, 0x6628f928706369b3, 0x96cb30b5652654a9, 0x8c32eeb4da359576, 0x4a2f7a64f59c373f);
/* ETA / gamma^2 */
static const fe FA_ETA = FE(0xfc5c6da6cc700853, 0xc202189a26ef95ce, 0xcc51f250e0c6d366, 0x2d96616aca4ca952, 0x1865dd69b46b2aed, 0x945ef4c9eb386e7f);
/* sign omega^2, for omega = gamma / SQRT(ETA) */
static const fe FA_W2 = FE(0x5b4a65ad1be0d24d, 0xb8f69418cd407a8e, 0x536c5d9b14a78395, 0x3acbd4cdb4b4b31e, 0xa87ba3d07470cc8c, 0xb771efe72493eda6);
/* omega^3 */
static const fe FA_W3 = FE(0x64bbc9a0c88a6faf, 0x7a3d6a22d87fc1c2, 0xdac87803c46a3d4f, 0xecf0dac81d261750, 0x42ea727d85ee64e9, 0xe5c5aedc85c3f6a4);
/* SQRT(ETA)^3 */
static const fe FA_MP = FE(0x6c59d210e7edc646, 0x89fde7470922878e, 0x81eac06723f96a6c, 0x680f0751c080be55, 0x77e75524a234fac8, 0x74048b321d99f459);
/* -SQRT2 ETA^3 / gamma^3 */
static const fe FA_MM = FE(0x11158c98d782ea3e, 0x42672922775530f8, 0x786f5e5ef183514b, 0x9304246bcd25294, 0xaa75fcd1505f6997, 0xc3f00dfeba3d1047);
/* w / omega */
static const fe FA_IP = FE(0x4324bdec9eb709da, 0xa8820ae324ae92b5, 0x51df0e97552736b2, 0xf174b1d125d5f4cf, 0xc2e260b2f977ade1, 0xe75816f742c7dc19);
/* -w / SQRT2 */
static const fe FA_IM = FE(0xa12947b50abccae7, 0x567c049b97f78102, 0x32cf4973ad875da9, 0x2b2137cf6d36bfb3, 0xa829477b859011c, 0x1df28d74f18b8f14);
/* 2^384 */
static const fe TWO384 = FE(0xffffffff00000001, 0xffffffff, 0x1, 0x0, 0x0, 0x0);
#elif CURVE == 521
/* the mask of: FR_B is not a square */
#define FR_FLIP 0xffffffffffffffff
/* -Z */
#define SSWU_MINUS_Z 4
/* 0 */
static const fe ZERO = FE(0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0);
/* 1 */
static const fe ONE = FE(0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0);
/* 3 */
static const fe THREE = FE(0x3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0);
/* b */
static const fe B = FE(0x3451fd46b503f00, 0xf7e20f4b0d3c7b, 0xbd3bb1bf07357, 0x147b1fa4dec594b, 0x18ef109e1561939, 0x26cc57cee2d2264, 0x540eea2da725b9, 0x2687e4a688682da, 0x51953eb9618e1c);
/* SQRT((4 - b^2) / 3) */
static const fe ETA = FE(0x38021d0996f8a14, 0x1a869ae00a71ce6, 0x39e23fff77c3657, 0x14558070a4bc8ac, 0x32db008ce4b75e9, 0x1c536cbfa4924e, 0x2371806c693e6d8, 0x25368815481ebcb, 0x11c11923d7e4f8f);
/* (b - ETA) / 2 */
static const fe X0 = FE(0x1e27f01e8f05a75, 0x3a7bc30a5330fca, 0x36d7dd923a1e7f, 0x12cf9a1d0484f, 0x330a080898551a8, 0x32839081744480a, 0x10e7b71b3899f70, 0x20a8ae48a024b87, 0x19ac1d63df19f46);
/* X0 + ETA */
static const fe X1 = FE(0x162a0d2825fe48a, 0x15025dea5da2cb1, 0x3d4fbdd89b654d7, 0x1468500ac1c10fb, 0x25e508957d0c791, 0x3448c74d6e8da59, 0x34593787a1d8648, 0x5df365de843752, 0xb6d3687b6feed6);
/* -Z, for Z = -4 */
static const fe SSWU_C1 = FE(0x4, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0);
/* SQRT(-Z) */
static const fe SSWU_C2 = FE(0x2, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0);
/* b / 12 */
static const fe FR_B = FE(0x145c2a708f15a95, 0x114a82bf0ebc50a, 0x25651a4ecfeb447, 0x31b4ed4dbd3b21b, 0x213ec0d2c72cc4, 0x89107513d91833, 0x207013e2e78987a, 0x2de0a8633608ae7, 0xb1771a8f72cbd7);
/* 12 / b */
static const fe FR_BINV = FE(0x347c3d98263fab6, 0x292563381c8612a, 0x1a2da6d0eadff96, 0x16e839c3fd1ba15, 0x8e3804698f1265, 0xe1e01bd6863282, 0x253df157bcfec40, 0x3e16f9879550eb0, 0x63ffb50fc2ae89);
/* -432 / b^2 */
static const fe FR_K = FE(0x1e5bf55bad6375, 0x3e1d7948e1a31c3, 0x3e9ed8a3c2200b8, 0x63867c6e7fef83, 0x3bd6b5332810005, 0x2fc2b63db43b6cd, 0x2eeeb077688e44f, 0x1254e74af7f0993, 0x148bfa5f420a349);
/* SQRT(2) */
static const fe SQRT2 = FE(0x0, 0x0, 0x0, 0x0, 0x20000000, 0x0, 0x0, 0x0, 0x0);
/* w / FR_B, for w = (FR_B^2)^((p + 1) / 8) */
static const fe FR_KP = FE(0x35d4484429eaa27, 0x1ee9954975e1947, 0x5acad4ac3f391b, 0xeddb684a024fe0, 0x1bf92d90d511d48, 0x34f2c8f44fae7e, 0x32e711732b9e47e, 0x2f66181b561a428, 0x1ffc915893b210f);
/* SQRT2 FR_KP */
static const fe FR_KM = FE(0x113eb9f9bf92d90, 0xae791f834f2c8f, 0x158690a32e71173, 0x24ec843ef66181b, 0x53d544fffc9158, 0x2ebc328faea2422, 0x187e7236f74caa4, 0x14049fc02d656a5, 0x1aa23a9076edb42);
/* 1 - FA_H1 FA_H2 */
static const fe FA_H0 = FE(0x2ed5928da5e3f61, 0x2de69071c3e2f1d, 0x1a5c1c9cf144f3, 0x1191555ece45767, 0x330466241c32a29, 0x2a45a1219dd02e1, 0x916bbf99b97b51, 0x3f56b79a4e92e1e, 0x19b0dec9284c5da);
/* (3 X0^2 - 3) / ETA^2 */
static const fe FA_H1 = FE(0xd7127d2eeaac2a, 0xd6f694f51b4104, 0xc9249a81ea40ba, 0x111914133b49a1d, 0x1f21a56bc6ca097, 0x2e56a90136d9b93, 0x381741d38afc092, 0x65a362204c7b44, 0x115a5f121f55e7a);
/* 3 X0 / ETA */
static const fe FA_H2 = FE(0x328ed82d11553d2, 0x329096b0ae4befb, 0x336db657e15bf45, 0x2ee6ebecc4b65e2, 0x20de5a943935f68, 0x11a956fec92646c, 0x7e8be2c7503f6d, 0x39a5c9ddfb384bb, 0xea5a0ede0aa185);
/* ETA^3 */
static const fe FA_ETA3 = FE(0x2270d03d8513e23, 0x584b8f3930f8be, 0x96a9dfd7e4b40c, 0x4110f5d20d7edc, 0x3c4a91022ebfb68, 0x39f64f93c09e898, 0x35109af93b3a7ce, 0x326d6a6fcf2ae8f, 0x1ab5eff996e6436);
/* X0 / ETA */
static const fe FA_X0 = FE(0x3b84f2b9b071bf0, 0x10dadce58f6ea53, 0x3bcf3cc7f5c9517, 0x3a4cf94eec3cca0, 0x204a1e316867522, 0x5e31cff9862179, 0x2a2ea0ed1abfcf, 0x288c989f53bd6e9, 0x1a3735a4a038b2c);
/* X1 / gamma^2, for gamma = 2 sign w and sign = -1 if FR_FLIP, else 1 */
static const fe FA_X1 = FE(0x1a3fbea5126ab3f, 0x2e671e83cebc3c4, 0x3071c70dd32d4f9, 0x21f9a5940f9c8b5, 0x4d62044478ab03, 0x37d8998fe6978f0, 0x115886994e79a5d, 0x1f6d92b4bde6b3a, 0x1680a48fe47ba69);
/* ETA / gamma^2 */
static const fe FA_ETA = FE(0x347f7d4a24d5682, 0x1cce3d079d78788, 0x20e38e1ba65a9f3, 0x3f34b281f3916b, 0x9ac40888f15607, 0x2fb1331fcd2f1e0, 0x22b10d329cf34bb, 0x3edb25697bcd674, 0xd01491fc8f74d2);
/* sign omega^2, for omega = gamma / SQRT(ETA) */
static const fe FA_W2 = FE(0x27adf72675a12a0, 0xb3c9343b4f46e2, 0x27df7ddaa3db8ba, 0x1188a6349d7ddc0, 0x2adc1420f044e17, 0x3ecbdffbaec0fb, 0x1c1f15f3672a8a, 0x1b0865bf8d28f46, 0x1c24ce6dc025cc8);
/* omega^3 */
static const fe FA_W3 = FE(0xa02bcdb9d8fa43, 0x27d44ad159686f4, 0x30ab5e718a4d8f7, 0x3742c8a0a43902f, 0x1708e0714744164, 0x1c238a04f3ad3a0, 0x18c04407f3b86e8, 0x1bf933841d1049b, 0x179c883e60167b8);
/* SQRT(ETA)^3 */
static const fe FA_MP = FE(0x22d14c7d28d1e63, 0x270ae0af4bef0b3, 0x118afab3bf4e90d, 0x2171ec4a0fa6c06, 0x1c45074f6f0d7b1, 0xfcf1bbe8ec85ef, 0x287787aa0f3b0a5, 0x26f288e69f49e4, 0x13ad4f9f13c7f9b);
/* -SQRT2 ETA^3 / gamma^3 */
static const fe FA_MM = FE(0x3b1ff57b8927900, 0x192502b65cd86de, 0x3f3989862b227aa, 0x116665bab9ebbc0, 0x38c021ebf83ef55, 0x2d854950a97db5d, 0x3a02da0d9453ec2, 0x1596e7fff4a404f, 0x7dd4a32e5b88e9);
/* w / omega */
static const fe FA_IP = FE(0x1cc1e4781ffc691, 0x2af3476c1a68713, 0x189d7125039e1b3, 0x3190a960b870b5c, 0x1a129f0101a67df, 0x3b5516cafa7306c, 0x202a84d4836f372, 0x7152b6a1471d49, 0x1084b0a5afd879e);
/* -w / SQRT2 */
static const fe FA_IM = FE(0x138065edef3e096, 0x2d56b8858322cdd, 0x95cbb681ff80e7, 0x153d52ec2b9a7d4, 0x103a36f4d0ef8f7, 0x3355c3a15b9267d, 0x34d6b95ed61d820, 0x2aa3c59660a074f, 0x18940bcd2606669);
/* the isogenous curve y^2 = x^3 + a x + b: a */
static const fe SW_A = FE(0x16b10b76393e0e2, 0x279eee4e7dd4c, 0x1e84011819eaaa8, 0x18dadf32fe24bec, 0x24f289ca27ef58c, 0x1f028ce42facd58, 0xdda15bb360ef49, 0x13e57d7516c28fc, 0x97f5435708aa54);
/* b */
static const fe SW_B = FE(0xdfea35c6b0a80d, 0x1b16e1e86e25531, 0x302330bad5af8f9, 0x14505c612ea3840, 0x2eabf4b2247273, 0x300c78f9ed1ea63, 0x3573878be85d98e, 0x4a4676fe916498, 0x1e2e6115829ee78);
/* 4 a */
static const fe SW_A4 = FE(0x1ac42dd8e4f8389, 0x9e7bb939f7531, 0x3a10046067aaaa0, 0x236b7ccbf892fb1, 0x13ca27289fbd631, 0x3c0a3390beb3562, 0x376856ecd83bd25, 0xf95f5d45b0a3f0, 0x5fd50d5c22a951);
/* the point (X(u), Y(u)) of the conic: X, coefficient 0 */
static const fe SW_X0 = FE(0x6efe0a62f2d2e0, 0x2d30a1532f03c89, 0x2946947db5a56dd, 0x1dc3adea6f152e5, 0x1d769fe39997c76, 0x49f2df0a26ab4, 0x20d62c3f46ccaac, 0x363b9df771a0166, 0x1aaf4d95e53579);
/* coefficient 1 */
static const fe SW_X1 = FE(0x1b1b12c36698e6f, 0x33777c3a468fb12, 0x3812e533a872637, 0x26b78833f9db3b, 0x1b58a7ce30138f0, 0x3609eb8547e7927, 0x18357ce3fe7c16d, 0x3949c8e698c0630, 0xbadb6172d6baed);
/* coefficient 2 */
static const fe SW_X2 = FE(0x2acaedfa0a8a34c, 0xdb75307e5402d3, 0x1db4b2139a8eec4, 0x28e24289e4ac6d4, 0x377efce4e004109, 0x196b8cc1ab7ea94, 0x30e8436b575efd, 0xd90a1ae11117d9, 0x829749c90d8998);
/* Y, coefficient 0 */
static const fe SW_Y0 = FE(0x18b6583cf1eaf79, 0x1ff48a38c704745, 0xd69301bc3ba78b, 0x1d2286ca73117a7, 0x3180d7fa88fc8ec, 0x1d2e47da15be8bb, 0x30ed2ee34cd85bb, 0xf016ec3d6db095, 0x73aedd228d0a79);
/* coefficient 1 */
static const fe SW_Y1 = FE(0xfad8a8932709c4, 0x283e599a558fccc, 0x258c7e6bdb8ae, 0x237f6e0bcb3ce7b, 0x2ee25bd19530b8d, 0x127ada67215343c, 0x22caa5aad9bbdc, 0x38478c2a7fc15e6, 0x1e23a240588c4d0);
/* the isogeny x + M / K + N / K^2: K, monic of degree 2, coefficient 0 */
static const fe SW_K0 = FE(0x287f59f8d133701, 0x23e6bf3de078655, 0x36ce4e8d26536f6, 0x45942dec2ed63c, 0x256016a201627ba, 0x2a53b96d24d6cb8, 0x17c717140c687be, 0x2a944bab2bea708, 0x83472d990713ad);
/* coefficient 1 */
static const fe SW_K1 = FE(0x37bc8b66531fd8a, 0x3e35617795f9b71, 0x143721db5772187, 0x2206d1f360b01aa, 0x9f8f9c918f9933, 0x276e09b2ba3c794, 0x2e38f2b3676749c, 0x2a664702ae36b84, 0xc7e0b709c7edf0);
/* M, coefficient 0 */
static const fe SW_M0 = FE(0x24440c38834b205, 0x14481bb2bca307f, 0x9967b2b6060d6a, 0x1792165b22d6ff, 0x39db65292e96ed9, 0x38a1fdff68675df, 0x2a12cdb829b9c5a, 0x8738e5a7793188, 0x208c2dc24d84c9);
/* coefficient 1 */
static const fe SW_M1 = FE(0x11569be471d94d7, 0xcd4b962dc7f90f, 0x2c80cd04d1fbbbb, 0x382bc63d6607595, 0x143081f53b2fde8, 0x633b5c73cbc2ab, 0x2c5378bd79c975, 0x10c77f7dd15a1cc, 0xeb310d77ce8877);
/* N, coefficient 0 */
static const fe SW_N0 = FE(0x6f338393843a90, 0x1d7f49f2849bbac, 0x22974dbd6af67fa, 0x23ad66bd3f055b1, 0xb9042a357e85bd, 0x16bb6659187d214, 0x107462836e04a1b, 0x220f6dcc94936df, 0x4690b6bece6925);
/* coefficient 1 */
static const fe SW_N1 = FE(0xfcbefe42e3f8c9, 0xa0d9b1e7ace4ae, 0x2cd6c5d879954ca, 0x384d961a14d4965, 0x1d3244a344df948, 0xfd22a0a17074be, 0x3a0394794f54da4, 0x1c39997680cf214, 0xad83a9cc158200);
#endif
