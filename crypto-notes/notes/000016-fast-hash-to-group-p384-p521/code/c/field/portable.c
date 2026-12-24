/* The field routines in C, straight-line, with the contracts of routines.h.  The backend portable takes all of them;
 * adx and ifma take the last reductions and the zero test.  lean/ reads this text and proves the contracts. */
#include "helpers.h"

/* ---- P-384, six words ---- */

/* r = a b; a, b any six words, r below p.
 * Six rows, each added on two chains of carries, give twelve words. These are folded twice by 2^384 = 2^128 + 2^96 -
 * 2^32 + 1, with 2^384 - p added once on the way, so that the last carry tells whether p has to be added back. */
FASTP_LAYER void fastp384_fe_mul_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) {
  hold(r);
  hold(b);
  u64 a0 = a[0];
  u64 a1 = a[1];
  u64 a2 = a[2];
  u64 a3 = a[3];
  u64 a4 = a[4];
  u64 a5 = a[5];
  u64 b0 = b[0];
  u64 b1 = b[1];
  u128 t0 = mulw(b0, a0);
  u128 t1 = mulw(b0, a2);
  u128 t2 = mulw(b0, a4);
  u128 t3 = mulw(b0, a1);
  u128 t4 = mulw(b0, a3);
  u128 t5 = mulw(b0, a5);
  carry c5 = 0;
  u64 t6, t7, t8, t9, t10;
  adds5(&c5, &t6, (u64)(t0 >> 64), (u64)t3, &t7, (u64)t1, (u64)(t3 >> 64), &t8, (u64)(t1 >> 64),
          (u64)t4, &t9, (u64)t2, (u64)(t4 >> 64), &t10, (u64)(t2 >> 64), (u64)t5);
  u64 t11 = addc(&c5, (u64)(t5 >> 64), 0);
  u128 t12 = mulw(b1, a1);
  u128 t13 = mulw(b1, a3);
  u128 t14 = mulw(b1, a5);
  carry c14 = 0;
  u64 t15, t16, t17, t18, t19;
  adds5(&c14, &t15, t7, (u64)t12, &t16, t8, (u64)(t12 >> 64), &t17, t9, (u64)t13, &t18, t10,
          (u64)(t13 >> 64), &t19, t11, (u64)t14);
  u64 t20 = addc(&c14, (u64)(t14 >> 64), 0);
  u128 t21 = mulw(b1, a0);
  u128 t22 = mulw(b1, a2);
  u128 t23 = mulw(b1, a4);
  carry c23 = 0;
  u64 t24, t25, t26, t27, t28, t29;
  adds6(&c23, &t24, t6, (u64)t21, &t25, t15, (u64)(t21 >> 64), &t26, t16, (u64)t22, &t27, t17,
          (u64)(t22 >> 64), &t28, t18, (u64)t23, &t29, t19, (u64)(t23 >> 64));
  u64 t30 = addc(&c23, t20, 0);
  take(b);
  u64 b2 = b[2];
  u128 t31 = mulw(b2, a1);
  u128 t32 = mulw(b2, a3);
  u128 t33 = mulw(b2, a5);
  carry c33 = 0;
  u64 t34, t35, t36, t37, t38;
  adds5(&c33, &t34, t26, (u64)t31, &t35, t27, (u64)(t31 >> 64), &t36, t28, (u64)t32, &t37, t29,
          (u64)(t32 >> 64), &t38, t30, (u64)t33);
  u64 t39 = addc(&c33, (u64)(t33 >> 64), 0);
  u128 t40 = mulw(b2, a0);
  u128 t41 = mulw(b2, a2);
  u128 t42 = mulw(b2, a4);
  carry c42 = 0;
  u64 t43, t44, t45, t46, t47, t48;
  adds6(&c42, &t43, t25, (u64)t40, &t44, t34, (u64)(t40 >> 64), &t45, t35, (u64)t41, &t46, t36,
          (u64)(t41 >> 64), &t47, t37, (u64)t42, &t48, t38, (u64)(t42 >> 64));
  u64 t49 = addc(&c42, t39, 0);
  take(b);
  u64 b3 = b[3];
  u128 t50 = mulw(b3, a1);
  u128 t51 = mulw(b3, a3);
  u128 t52 = mulw(b3, a5);
  carry c52 = 0;
  u64 t53, t54, t55, t56, t57;
  adds5(&c52, &t53, t45, (u64)t50, &t54, t46, (u64)(t50 >> 64), &t55, t47, (u64)t51, &t56, t48,
          (u64)(t51 >> 64), &t57, t49, (u64)t52);
  u64 t58 = addc(&c52, (u64)(t52 >> 64), 0);
  u128 t59 = mulw(b3, a0);
  u128 t60 = mulw(b3, a2);
  u128 t61 = mulw(b3, a4);
  carry c61 = 0;
  u64 t62, t63, t64, t65, t66, t67;
  adds6(&c61, &t62, t44, (u64)t59, &t63, t53, (u64)(t59 >> 64), &t64, t54, (u64)t60, &t65, t55,
          (u64)(t60 >> 64), &t66, t56, (u64)t61, &t67, t57, (u64)(t61 >> 64));
  u64 t68 = addc(&c61, t58, 0);
  take(b);
  u64 b4 = b[4];
  u128 t69 = mulw(b4, a1);
  u128 t70 = mulw(b4, a3);
  u128 t71 = mulw(b4, a5);
  carry c71 = 0;
  u64 t72, t73, t74, t75, t76;
  adds5(&c71, &t72, t64, (u64)t69, &t73, t65, (u64)(t69 >> 64), &t74, t66, (u64)t70, &t75, t67,
          (u64)(t70 >> 64), &t76, t68, (u64)t71);
  u64 t77 = addc(&c71, (u64)(t71 >> 64), 0);
  u128 t78 = mulw(b4, a0);
  u128 t79 = mulw(b4, a2);
  u128 t80 = mulw(b4, a4);
  carry c80 = 0;
  u64 t81, t82, t83, t84, t85, t86;
  adds6(&c80, &t81, t63, (u64)t78, &t82, t72, (u64)(t78 >> 64), &t83, t73, (u64)t79, &t84, t74,
          (u64)(t79 >> 64), &t85, t75, (u64)t80, &t86, t76, (u64)(t80 >> 64));
  u64 t87 = addc(&c80, t77, 0);
  take(b);
  u64 b5 = b[5];
  u128 t88 = mulw(b5, a1);
  u128 t89 = mulw(b5, a3);
  u128 t90 = mulw(b5, a5);
  carry c90 = 0;
  u64 t91, t92, t93, t94, t95;
  adds5(&c90, &t91, t83, (u64)t88, &t92, t84, (u64)(t88 >> 64), &t93, t85, (u64)t89, &t94, t86,
          (u64)(t89 >> 64), &t95, t87, (u64)t90);
  u64 t96 = addc(&c90, (u64)(t90 >> 64), 0);
  u128 t97 = mulw(b5, a0);
  u128 t98 = mulw(b5, a2);
  u128 t99 = mulw(b5, a4);
  carry c99 = 0;
  u64 t100, t101, t102, t103, t104, t105;
  adds6(&c99, &t100, t82, (u64)t97, &t101, t91, (u64)(t97 >> 64), &t102, t92, (u64)t98, &t103, t93,
          (u64)(t98 >> 64), &t104, t94, (u64)t99, &t105, t95, (u64)(t99 >> 64));
  u64 t106 = addc(&c99, t96, 0);
  /* first fold: words 9 to 11 into words 3 to 8 */
  carry c106 = 0;
  u64 t107, t108, t109, t110, t111;
  adds5(&c106, &t107, t62, t104, &t108, t81, t105, &t109, t100, t106, &t110, t101, t105, &t111, t102, t106);
  u64 t112 = addc(&c106, 0, 0);
  u64 t113 = t104 << 32;
  u64 t114 = shrd(t104, t105, 32);
  u64 t115 = shrd(t105, t106, 32);
  u64 t116 = t106 >> 32;
  carry c116 = 0;
  u64 t117, t118, t119, t120;
  subs4(&c116, &t117, t107, t113, &t118, t113, t114, &t119, t114, t115, &t120, t115, t116);
  u64 t121 = subb(&c116, t116, 0);
  carry c121 = 0;
  u64 t122, t123;
  adds2(&c121, &t122, t119, t104, &t123, t120, 1);
  u64 t124 = addc(&c121, t121, 0);
  carry c124 = 0;
  u64 t125, t126, t127, t128, t129;
  adds5(&c124, &t125, t108, t118, &t126, t109, t122, &t127, t110, t123, &t128, t111, t124, &t129, t103, t112);
  u64 t130 = (u64)c124;
  /* second fold: words 6 to 8 and the carry into words 0 to 5 */
  carry c130 = 0;
  u64 t131, t132, t133, t134, t135;
  adds5(&c130, &t131, (u64)t0, t127, &t132, t24, t128, &t133, t43, t129, &t134, t117, t128, &t135, t125,
          t129);
  u64 t136 = addc(&c130, t130, 0);
  u64 t137 = t127 << 32;
  u64 t138 = shrd(t127, t128, 32);
  u64 t139 = shrd(t128, t129, 32);
  u64 t140 = shrd(t129, t130, 32);
  carry c140 = 0;
  u64 t141, t142, t143, t144;
  subs4(&c140, &t141, t131, t137, &t142, t137, t138, &t143, t138, t139, &t144, t139, t140);
  u64 t145 = subb(&c140, t140, 0);
  carry c145 = 0;
  u64 t146, t147;
  adds2(&c145, &t146, t143, t127, &t147, t144, t130);
  u64 t148 = addc(&c145, t145, 0);
  carry c148 = 0;
  u64 t149, t150, t151, t152, t153;
  adds5(&c148, &t149, t132, t142, &t150, t133, t146, &t151, t134, t147, &t152, t135, t148, &t153, t126, t136);
  /* p, unless the sum carried */
  u64 t154 = ~carry_mask(c148);
  u64 t155 = keep(t154 & 0xffffffff);
  u64 t156 = keep(t154 << 32);
  u64 t157 = keep(t154 + t154);
  carry c157 = 0;
  u64 t158, t159, t160, t161, t162, t163;
  adds6(&c157, &t158, t141, t155, &t159, t149, t156, &t160, t150, t157, &t161, t151, t154, &t162, t152, t154,
          &t163, t153, t154);
  take(r);
  r[0] = t158;
  r[1] = t159;
  r[2] = t160;
  r[3] = t161;
  r[4] = t162;
  r[5] = t163;
}

/* r = a^2; a any six words, r below p. 15 cross products, doubled, and 6 squares; the same folds. */
FASTP_LAYER void fastp384_fe_sqr_portable(uint64_t r[6], const uint64_t a[6]) {
  hold(r);
  u64 a0 = a[0];
  u64 a1 = a[1];
  u64 a2 = a[2];
  u64 a3 = a[3];
  u64 a4 = a[4];
  u64 a5 = a[5];
  u128 t0 = mulw(a0, a1);
  u64 t1 = (u64)t0;
  u128 t2 = mulw(a0, a3);
  u128 t3 = mulw(a0, a5);
  u128 t4 = mulw(a0, a2);
  u128 t5 = mulw(a0, a4);
  carry c5 = 0;
  u64 t6, t7, t8, t9;
  adds4(&c5, &t6, (u64)(t0 >> 64), (u64)t4, &t7, (u64)t2, (u64)(t4 >> 64), &t8, (u64)(t2 >> 64),
          (u64)t5, &t9, (u64)t3, (u64)(t5 >> 64));
  u64 t10 = addc(&c5, (u64)(t3 >> 64), 0);
  u128 t11 = mulw(a1, a5);
  u128 t12 = mulw(a1, a2);
  u128 t13 = mulw(a1, a4);
  carry c13 = 0;
  u64 t14, t15, t16, t17;
  adds4(&c13, &t14, t7, (u64)t12, &t15, t8, (u64)(t12 >> 64), &t16, t9, (u64)t13, &t17, t10,
          (u64)(t13 >> 64));
  u64 t18 = addc(&c13, (u64)(t11 >> 64), 0);
  u128 t19 = mulw(a1, a3);
  carry c19 = 0;
  u64 t20, t21, t22;
  adds3(&c19, &t20, t15, (u64)t19, &t21, t16, (u64)(t19 >> 64), &t22, t17, (u64)t11);
  u64 t23 = addc(&c19, t18, 0);
  u128 t24 = mulw(a2, a5);
  u128 t25 = mulw(a2, a3);
  carry c25 = 0;
  u64 t26, t27, t28;
  adds3(&c25, &t26, t21, (u64)t25, &t27, t22, (u64)(t25 >> 64), &t28, t23, (u64)t24);
  u64 t29 = addc(&c25, (u64)(t24 >> 64), 0);
  u128 t30 = mulw(a2, a4);
  carry c30 = 0;
  u64 t31, t32;
  adds2(&c30, &t31, t27, (u64)t30, &t32, t28, (u64)(t30 >> 64));
  u64 t33 = addc(&c30, t29, 0);
  u128 t34 = mulw(a3, a5);
  u128 t35 = mulw(a3, a4);
  carry c35 = 0;
  u64 t36, t37;
  adds2(&c35, &t36, t32, (u64)t35, &t37, t33, (u64)(t35 >> 64));
  u64 t38 = addc(&c35, (u64)(t34 >> 64), 0);
  carry c38 = 0;
  u64 t39 = addc(&c38, t37, (u64)t34);
  u64 t40 = addc(&c38, t38, 0);
  u128 t41 = mulw(a4, a5);
  carry c41 = 0;
  u64 t42 = addc(&c41, t40, (u64)t41);
  u64 t43 = addc(&c41, (u64)(t41 >> 64), 0);
  /* twice the cross products, plus the squares */
  carry c43 = 0;
  u64 t44, t45, t46, t47, t48, t49;
  adds6(&c43, &t44, 0, 0, &t45, t1, t1, &t46, t6, t6, &t47, t14, t14, &t48, t20, t20, &t49, t26, t26);
  u64 t50, t51, t52, t53, t54;
  adds5(&c43, &t50, t31, t31, &t51, t36, t36, &t52, t39, t39, &t53, t42, t42, &t54, t43, t43);
  u128 t55 = mulw(a0, a0);
  u128 t56 = mulw(a1, a1);
  u128 t57 = mulw(a2, a2);
  u128 t58 = mulw(a3, a3);
  u128 t59 = mulw(a4, a4);
  u128 t60 = mulw(a5, a5);
  carry c60 = 0;
  u64 t61, t62, t63, t64, t65, t66;
  adds6(&c60, &t61, t44, (u64)t55, &t62, t45, (u64)(t55 >> 64), &t63, t46, (u64)t56, &t64, t47,
          (u64)(t56 >> 64), &t65, t48, (u64)t57, &t66, t49, (u64)(t57 >> 64));
  u64 t67, t68, t69, t70, t71, t72;
  adds6(&c60, &t67, t50, (u64)t58, &t68, t51, (u64)(t58 >> 64), &t69, t52, (u64)t59, &t70, t53,
          (u64)(t59 >> 64), &t71, t54, (u64)t60, &t72, (u64)c43, (u64)(t60 >> 64));
  /* first fold */
  carry c72 = 0;
  u64 t73, t74, t75, t76, t77;
  adds5(&c72, &t73, t64, t70, &t74, t65, t71, &t75, t66, t72, &t76, t67, t71, &t77, t68, t72);
  u64 t78 = addc(&c72, 0, 0);
  u64 t79 = t70 << 32;
  u64 t80 = shrd(t70, t71, 32);
  u64 t81 = shrd(t71, t72, 32);
  u64 t82 = t72 >> 32;
  carry c82 = 0;
  u64 t83, t84, t85, t86;
  subs4(&c82, &t83, t73, t79, &t84, t79, t80, &t85, t80, t81, &t86, t81, t82);
  u64 t87 = subb(&c82, t82, 0);
  carry c87 = 0;
  u64 t88, t89;
  adds2(&c87, &t88, t85, t70, &t89, t86, 1);
  u64 t90 = addc(&c87, t87, 0);
  carry c90 = 0;
  u64 t91, t92, t93, t94, t95;
  adds5(&c90, &t91, t74, t84, &t92, t75, t88, &t93, t76, t89, &t94, t77, t90, &t95, t69, t78);
  u64 t96 = (u64)c90;
  /* second fold */
  carry c96 = 0;
  u64 t97, t98, t99, t100, t101;
  adds5(&c96, &t97, t61, t93, &t98, t62, t94, &t99, t63, t95, &t100, t83, t94, &t101, t91, t95);
  u64 t102 = addc(&c96, t96, 0);
  u64 t103 = t93 << 32;
  u64 t104 = shrd(t93, t94, 32);
  u64 t105 = shrd(t94, t95, 32);
  u64 t106 = shrd(t95, t96, 32);
  carry c106 = 0;
  u64 t107, t108, t109, t110;
  subs4(&c106, &t107, t97, t103, &t108, t103, t104, &t109, t104, t105, &t110, t105, t106);
  u64 t111 = subb(&c106, t106, 0);
  carry c111 = 0;
  u64 t112, t113;
  adds2(&c111, &t112, t109, t93, &t113, t110, t96);
  u64 t114 = addc(&c111, t111, 0);
  carry c114 = 0;
  u64 t115, t116, t117, t118, t119;
  adds5(&c114, &t115, t98, t108, &t116, t99, t112, &t117, t100, t113, &t118, t101, t114, &t119, t92, t102);
  /* p, unless the sum carried */
  u64 t120 = ~carry_mask(c114);
  u64 t121 = keep(t120 & 0xffffffff);
  u64 t122 = keep(t120 << 32);
  u64 t123 = keep(t120 + t120);
  carry c123 = 0;
  u64 t124, t125, t126, t127, t128, t129;
  adds6(&c123, &t124, t107, t121, &t125, t115, t122, &t126, t116, t123, &t127, t117, t120, &t128, t118, t120,
          &t129, t119, t120);
  take(r);
  r[0] = t124;
  r[1] = t125;
  r[2] = t126;
  r[3] = t127;
  r[4] = t128;
  r[5] = t129;
}

/* r = a + b, all below p: the sum, less p unless that borrows from the seventh word. */
FASTP_LAYER void fastp384_fe_add_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) {
  hold(r);
  u64 a0 = ld(a, 0);
  u64 a1 = ld(a, 1);
  u64 a2 = ld(a, 2);
  u64 a3 = ld(a, 3);
  u64 a4 = ld(a, 4);
  u64 a5 = ld(a, 5);
  u64 b0 = ld(b, 0);
  u64 b1 = ld(b, 1);
  u64 b2 = ld(b, 2);
  u64 b3 = ld(b, 3);
  u64 b4 = ld(b, 4);
  u64 b5 = ld(b, 5);
  carry c0 = 0;
  u64 t0, t1, t2, t3, t4, t5;
  adds6(&c0, &t0, a0, b0, &t1, a1, b1, &t2, a2, b2, &t3, a3, b3, &t4, a4, b4, &t5, a5, b5);
  carry c5 = 0;
  u64 t6, t7, t8, t9, t10, t11;
  subs6(&c5, &t6, t0, 0xffffffff, &t7, t1, 0xffffffff00000000u, &t8, t2, 0xfffffffffffffffeu, &t9, t3,
          0xffffffffffffffffu, &t10, t4, 0xffffffffffffffffu, &t11, t5, 0xffffffffffffffffu);
  subb(&c5, (u64)c0, 0);
  u64 t12 = carry_mask(c5);
  take(r);
  r[0] = choose(t12, t0, t6);
  r[1] = choose(t12, t1, t7);
  r[2] = choose(t12, t2, t8);
  r[3] = choose(t12, t3, t9);
  r[4] = choose(t12, t4, t10);
  r[5] = choose(t12, t5, t11);
}

/* r = a - b, all below p: the difference, plus the words of p under the mask of the borrow. */
FASTP_LAYER void fastp384_fe_sub_portable(uint64_t r[6], const uint64_t a[6], const uint64_t b[6]) {
  hold(r);
  u64 a0 = ld(a, 0);
  u64 a1 = ld(a, 1);
  u64 a2 = ld(a, 2);
  u64 a3 = ld(a, 3);
  u64 a4 = ld(a, 4);
  u64 a5 = ld(a, 5);
  u64 b0 = ld(b, 0);
  u64 b1 = ld(b, 1);
  u64 b2 = ld(b, 2);
  u64 b3 = ld(b, 3);
  u64 b4 = ld(b, 4);
  u64 b5 = ld(b, 5);
  carry c0 = 0;
  u64 t0, t1, t2, t3, t4, t5;
  subs6(&c0, &t0, a0, b0, &t1, a1, b1, &t2, a2, b2, &t3, a3, b3, &t4, a4, b4, &t5, a5, b5);
  u64 t6 = carry_mask(c0);
  carry c6 = 0;
  u64 t7, t8, t9, t10, t11, t12;
  adds6(&c6, &t7, t0, t6 & 0xffffffff, &t8, t1, t6 & 0xffffffff00000000u, &t9, t2, t6
          & 0xfffffffffffffffeu, &t10, t3, t6, &t11, t4, t6, &t12, t5, t6);
  take(r);
  r[0] = t7;
  r[1] = t8;
  r[2] = t9;
  r[3] = t10;
  r[4] = t11;
  r[5] = t12;
}

/* r = a mod p; a any six words, hence below 2 p: a - p unless that borrows. */
FASTP_LAYER void fastp384_fe_tighten_portable(uint64_t r[6], const uint64_t a[6]) {
  u64 a0 = ld(a, 0);
  u64 a1 = ld(a, 1);
  u64 a2 = ld(a, 2);
  u64 a3 = ld(a, 3);
  u64 a4 = ld(a, 4);
  u64 a5 = ld(a, 5);
  carry c0 = 0;
  u64 t0, t1, t2, t3, t4, t5;
  subs6(&c0, &t0, a0, 0xffffffff, &t1, a1, 0xffffffff00000000u, &t2, a2, 0xfffffffffffffffeu, &t3, a3,
          0xffffffffffffffffu, &t4, a4, 0xffffffffffffffffu, &t5, a5, 0xffffffffffffffffu);
  u64 t6 = carry_mask(c0);
  r[0] = choose(t6, a0, t0);
  r[1] = choose(t6, a1, t1);
  r[2] = choose(t6, a2, t2);
  r[3] = choose(t6, a3, t3);
  r[4] = choose(t6, a4, t4);
  r[5] = choose(t6, a5, t5);
}

/* r = w. */
FASTP_LAYER void fastp384_fe_from_words_portable(uint64_t r[6], const uint64_t w[6]) {
  copy(r, w, 6);
}

/* The mask of a = 0 mod p; a any six words. */
FASTP_LAYER uint64_t fastp384_fe_is_zero_portable(const uint64_t a[6]) {
  room(w, 6);
  hold(w);
  fastp384_fe_tighten_portable(w, a);
  take(w);
  u64 w0 = ld(w, 0);
  u64 w1 = ld(w, 1);
  u64 w2 = ld(w, 2);
  u64 w3 = ld(w, 3);
  u64 w4 = ld(w, 4);
  u64 w5 = ld(w, 5);
  return is_zero(w0 | w1 | w2 | w3 | w4 | w5);
}

/* w = the big-endian number b. */
FASTP_LAYER void fastp384_words_from_bytes_portable(uint64_t w[6], const uint8_t b[48]) {
  u64 t0 = load_be64(&b[32]);
  u64 t1 = load_be64(&b[24]);
  u64 t2 = load_be64(&b[16]);
  u64 t3 = load_be64(&b[8]);
  u64 t4 = load_be64(b);
  w[0] = load_be64(&b[40]);
  w[1] = t0;
  w[2] = t1;
  w[3] = t2;
  w[4] = t3;
  w[5] = t4;
}

/* b = w in big-endian bytes under the mask, else zeros; w fits the length of b. */
FASTP_LAYER void fastp384_words_to_bytes_portable(uint8_t b[48], const uint64_t w[6], uint64_t mask) {
  u64 w0 = ld(w, 0);
  u64 w1 = ld(w, 1);
  u64 w2 = ld(w, 2);
  u64 w3 = ld(w, 3);
  u64 w4 = ld(w, 4);
  u64 w5 = ld(w, 5);
  store_be64(&b[40], w0 & mask);
  store_be64(&b[32], w1 & mask);
  store_be64(&b[24], w2 & mask);
  store_be64(&b[16], w3 & mask);
  store_be64(&b[8], w4 & mask);
  store_be64(b, w5 & mask);
}

/* ---- P-521, nine limbs of 58 bits ---- */

/* r = a b; a, b loose, r tight.
 * As 2^(58 9) = 2 mod p, the product of limbs i and j falls into column i + j, or doubled (d = 2 b) into column i +
 * j - 9. Each column takes the carry of the one before, and what leaves limb 8 enters limbs 0 and 1. */
FASTP_LAYER void fastp521_fe_mul_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) {
  room(d, 9);
  in_memory(d);
  hold(r);
  hold(a);
  u64 t0 = 2 * ld(b, 1);
  u64 t1 = 2 * ld(b, 2);
  u64 t2 = 2 * ld(b, 3);
  u64 t3 = 2 * ld(b, 4);
  u64 t4 = 2 * ld(b, 5);
  u64 t5 = 2 * ld(b, 6);
  u64 t6 = 2 * ld(b, 7);
  u64 t7 = 2 * ld(b, 8);
  d[0] = 2 * ld(b, 0);
  d[1] = t0;
  d[2] = t1;
  d[3] = t2;
  d[4] = t3;
  d[5] = t4;
  d[6] = t5;
  d[7] = t6;
  d[8] = t7;
  take(a);
  u128 t8 = keep128(mulw(ld(a, 0), ld(b, 0)));
  u128 t9 = mac(t8, ld(a, 1), ld(d, 8));
  u128 t10 = mac(t9, ld(a, 2), ld(d, 7));
  u128 t11 = mac(t10, ld(a, 3), ld(d, 6));
  u128 t12 = mac(t11, ld(a, 4), ld(d, 5));
  u128 t13 = mac(t12, ld(a, 5), ld(d, 4));
  u128 t14 = mac(t13, ld(a, 6), ld(d, 3));
  u128 t15 = mac(t14, ld(a, 7), ld(d, 2));
  u128 c0 = mac(t15, ld(a, 8), ld(d, 1));
  take(r);
  r[0] = (u64)c0 & 0x3ffffffffffffff;
  u128 t16 = keep128(mulw(ld(a, 0), ld(b, 1)));
  u128 t17 = mac(t16, ld(a, 1), ld(b, 0));
  u128 t18 = mac(t17, ld(a, 2), ld(d, 8));
  u128 t19 = mac(t18, ld(a, 3), ld(d, 7));
  u128 t20 = mac(t19, ld(a, 4), ld(d, 6));
  u128 t21 = mac(t20, ld(a, 5), ld(d, 5));
  u128 t22 = mac(t21, ld(a, 6), ld(d, 4));
  u128 t23 = mac(t22, ld(a, 7), ld(d, 3));
  u128 t24 = mac(t23, ld(a, 8), ld(d, 2));
  u128 c1 = t24 + (c0 >> 58);
  r[1] = (u64)c1 & 0x3ffffffffffffff;
  u128 t25 = keep128(mulw(ld(a, 0), ld(b, 2)));
  u128 t26 = mac(t25, ld(a, 1), ld(b, 1));
  u128 t27 = mac(t26, ld(a, 2), ld(b, 0));
  u128 t28 = mac(t27, ld(a, 3), ld(d, 8));
  u128 t29 = mac(t28, ld(a, 4), ld(d, 7));
  u128 t30 = mac(t29, ld(a, 5), ld(d, 6));
  u128 t31 = mac(t30, ld(a, 6), ld(d, 5));
  u128 t32 = mac(t31, ld(a, 7), ld(d, 4));
  u128 t33 = mac(t32, ld(a, 8), ld(d, 3));
  u128 c2 = t33 + (c1 >> 58);
  r[2] = (u64)c2 & 0x3ffffffffffffff;
  u128 t34 = keep128(mulw(ld(a, 0), ld(b, 3)));
  u128 t35 = mac(t34, ld(a, 1), ld(b, 2));
  u128 t36 = mac(t35, ld(a, 2), ld(b, 1));
  u128 t37 = mac(t36, ld(a, 3), ld(b, 0));
  u128 t38 = mac(t37, ld(a, 4), ld(d, 8));
  u128 t39 = mac(t38, ld(a, 5), ld(d, 7));
  u128 t40 = mac(t39, ld(a, 6), ld(d, 6));
  u128 t41 = mac(t40, ld(a, 7), ld(d, 5));
  u128 t42 = mac(t41, ld(a, 8), ld(d, 4));
  u128 c3 = t42 + (c2 >> 58);
  r[3] = (u64)c3 & 0x3ffffffffffffff;
  u128 t43 = keep128(mulw(ld(a, 0), ld(b, 4)));
  u128 t44 = mac(t43, ld(a, 1), ld(b, 3));
  u128 t45 = mac(t44, ld(a, 2), ld(b, 2));
  u128 t46 = mac(t45, ld(a, 3), ld(b, 1));
  u128 t47 = mac(t46, ld(a, 4), ld(b, 0));
  u128 t48 = mac(t47, ld(a, 5), ld(d, 8));
  u128 t49 = mac(t48, ld(a, 6), ld(d, 7));
  u128 t50 = mac(t49, ld(a, 7), ld(d, 6));
  u128 t51 = mac(t50, ld(a, 8), ld(d, 5));
  u128 c4 = t51 + (c3 >> 58);
  r[4] = (u64)c4 & 0x3ffffffffffffff;
  u128 t52 = keep128(mulw(ld(a, 0), ld(b, 5)));
  u128 t53 = mac(t52, ld(a, 1), ld(b, 4));
  u128 t54 = mac(t53, ld(a, 2), ld(b, 3));
  u128 t55 = mac(t54, ld(a, 3), ld(b, 2));
  u128 t56 = mac(t55, ld(a, 4), ld(b, 1));
  u128 t57 = mac(t56, ld(a, 5), ld(b, 0));
  u128 t58 = mac(t57, ld(a, 6), ld(d, 8));
  u128 t59 = mac(t58, ld(a, 7), ld(d, 7));
  u128 t60 = mac(t59, ld(a, 8), ld(d, 6));
  u128 c5 = t60 + (c4 >> 58);
  r[5] = (u64)c5 & 0x3ffffffffffffff;
  u128 t61 = keep128(mulw(ld(a, 0), ld(b, 6)));
  u128 t62 = mac(t61, ld(a, 1), ld(b, 5));
  u128 t63 = mac(t62, ld(a, 2), ld(b, 4));
  u128 t64 = mac(t63, ld(a, 3), ld(b, 3));
  u128 t65 = mac(t64, ld(a, 4), ld(b, 2));
  u128 t66 = mac(t65, ld(a, 5), ld(b, 1));
  u128 t67 = mac(t66, ld(a, 6), ld(b, 0));
  u128 t68 = mac(t67, ld(a, 7), ld(d, 8));
  u128 t69 = mac(t68, ld(a, 8), ld(d, 7));
  u128 c6 = t69 + (c5 >> 58);
  r[6] = (u64)c6 & 0x3ffffffffffffff;
  u128 t70 = keep128(mulw(ld(a, 0), ld(b, 7)));
  u128 t71 = mac(t70, ld(a, 1), ld(b, 6));
  u128 t72 = mac(t71, ld(a, 2), ld(b, 5));
  u128 t73 = mac(t72, ld(a, 3), ld(b, 4));
  u128 t74 = mac(t73, ld(a, 4), ld(b, 3));
  u128 t75 = mac(t74, ld(a, 5), ld(b, 2));
  u128 t76 = mac(t75, ld(a, 6), ld(b, 1));
  u128 t77 = mac(t76, ld(a, 7), ld(b, 0));
  u128 t78 = mac(t77, ld(a, 8), ld(d, 8));
  u128 c7 = t78 + (c6 >> 58);
  r[7] = (u64)c7 & 0x3ffffffffffffff;
  u128 t79 = keep128(mulw(ld(a, 0), ld(b, 8)));
  u128 t80 = mac(t79, ld(a, 1), ld(b, 7));
  u128 t81 = mac(t80, ld(a, 2), ld(b, 6));
  u128 t82 = mac(t81, ld(a, 3), ld(b, 5));
  u128 t83 = mac(t82, ld(a, 4), ld(b, 4));
  u128 t84 = mac(t83, ld(a, 5), ld(b, 3));
  u128 t85 = mac(t84, ld(a, 6), ld(b, 2));
  u128 t86 = mac(t85, ld(a, 7), ld(b, 1));
  u128 t87 = mac(t86, ld(a, 8), ld(b, 0));
  u128 c8 = t87 + (c7 >> 58);
  r[8] = (u64)c8 & 0x1ffffffffffffff;
  u128 t = (c8 >> 57) + (u128)ld(r, 0);
  u64 t88 = ld(r, 1) + (u64)(t >> 58);
  r[0] = (u64)t & 0x3ffffffffffffff;
  r[1] = t88;
}

/* r = a^2; a loose, r tight. The same columns, with each product of two different limbs taken once (d = 2 a). */
FASTP_LAYER void fastp521_fe_sqr_portable(uint64_t r[9], const uint64_t a[9]) {
  room(d, 9);
  in_memory(d);
  hold(r);
  u64 t0 = 2 * ld(a, 1);
  u64 t1 = 2 * ld(a, 2);
  u64 t2 = 2 * ld(a, 3);
  u64 t3 = 2 * ld(a, 4);
  u64 t4 = 2 * ld(a, 5);
  u64 t5 = 2 * ld(a, 6);
  u64 t6 = 2 * ld(a, 7);
  u64 t7 = 2 * ld(a, 8);
  d[0] = 2 * ld(a, 0);
  d[1] = t0;
  d[2] = t1;
  d[3] = t2;
  d[4] = t3;
  d[5] = t4;
  d[6] = t5;
  d[7] = t6;
  d[8] = t7;
  u128 t8 = keep128(mulw(ld(a, 0), ld(a, 0)));
  u128 t9 = mac(t8, ld(d, 1), ld(d, 8));
  u128 t10 = mac(t9, ld(d, 2), ld(d, 7));
  u128 t11 = mac(t10, ld(d, 3), ld(d, 6));
  u128 c0 = mac(t11, ld(d, 4), ld(d, 5));
  take(r);
  r[0] = (u64)c0 & 0x3ffffffffffffff;
  u128 t12 = keep128(mulw(ld(d, 0), ld(a, 1)));
  u128 t13 = mac(t12, ld(d, 2), ld(d, 8));
  u128 t14 = mac(t13, ld(d, 3), ld(d, 7));
  u128 t15 = mac(t14, ld(d, 4), ld(d, 6));
  u128 t16 = mac(t15, ld(a, 5), ld(d, 5));
  u128 c1 = t16 + (c0 >> 58);
  r[1] = (u64)c1 & 0x3ffffffffffffff;
  u128 t17 = keep128(mulw(ld(d, 0), ld(a, 2)));
  u128 t18 = mac(t17, ld(a, 1), ld(a, 1));
  u128 t19 = mac(t18, ld(d, 3), ld(d, 8));
  u128 t20 = mac(t19, ld(d, 4), ld(d, 7));
  u128 t21 = mac(t20, ld(d, 5), ld(d, 6));
  u128 c2 = t21 + (c1 >> 58);
  r[2] = (u64)c2 & 0x3ffffffffffffff;
  u128 t22 = keep128(mulw(ld(d, 0), ld(a, 3)));
  u128 t23 = mac(t22, ld(d, 1), ld(a, 2));
  u128 t24 = mac(t23, ld(d, 4), ld(d, 8));
  u128 t25 = mac(t24, ld(d, 5), ld(d, 7));
  u128 t26 = mac(t25, ld(a, 6), ld(d, 6));
  u128 c3 = t26 + (c2 >> 58);
  r[3] = (u64)c3 & 0x3ffffffffffffff;
  u128 t27 = keep128(mulw(ld(d, 0), ld(a, 4)));
  u128 t28 = mac(t27, ld(d, 1), ld(a, 3));
  u128 t29 = mac(t28, ld(a, 2), ld(a, 2));
  u128 t30 = mac(t29, ld(d, 5), ld(d, 8));
  u128 t31 = mac(t30, ld(d, 6), ld(d, 7));
  u128 c4 = t31 + (c3 >> 58);
  r[4] = (u64)c4 & 0x3ffffffffffffff;
  u128 t32 = keep128(mulw(ld(d, 0), ld(a, 5)));
  u128 t33 = mac(t32, ld(d, 1), ld(a, 4));
  u128 t34 = mac(t33, ld(d, 2), ld(a, 3));
  u128 t35 = mac(t34, ld(d, 6), ld(d, 8));
  u128 t36 = mac(t35, ld(a, 7), ld(d, 7));
  u128 c5 = t36 + (c4 >> 58);
  r[5] = (u64)c5 & 0x3ffffffffffffff;
  u128 t37 = keep128(mulw(ld(d, 0), ld(a, 6)));
  u128 t38 = mac(t37, ld(d, 1), ld(a, 5));
  u128 t39 = mac(t38, ld(d, 2), ld(a, 4));
  u128 t40 = mac(t39, ld(a, 3), ld(a, 3));
  u128 t41 = mac(t40, ld(d, 7), ld(d, 8));
  u128 c6 = t41 + (c5 >> 58);
  r[6] = (u64)c6 & 0x3ffffffffffffff;
  u128 t42 = keep128(mulw(ld(d, 0), ld(a, 7)));
  u128 t43 = mac(t42, ld(d, 1), ld(a, 6));
  u128 t44 = mac(t43, ld(d, 2), ld(a, 5));
  u128 t45 = mac(t44, ld(d, 3), ld(a, 4));
  u128 t46 = mac(t45, ld(a, 8), ld(d, 8));
  u128 c7 = t46 + (c6 >> 58);
  r[7] = (u64)c7 & 0x3ffffffffffffff;
  u128 t47 = keep128(mulw(ld(d, 0), ld(a, 8)));
  u128 t48 = mac(t47, ld(d, 1), ld(a, 7));
  u128 t49 = mac(t48, ld(d, 2), ld(a, 6));
  u128 t50 = mac(t49, ld(d, 3), ld(a, 5));
  u128 t51 = mac(t50, ld(a, 4), ld(a, 4));
  u128 c8 = t51 + (c7 >> 58);
  r[8] = (u64)c8 & 0x1ffffffffffffff;
  u128 t = (c8 >> 57) + (u128)ld(r, 0);
  u64 t52 = ld(r, 1) + (u64)(t >> 58);
  r[0] = (u64)t & 0x3ffffffffffffff;
  r[1] = t52;
}

/* r = a + b limb by limb; magnitudes add. */
FASTP_LAYER void fastp521_fe_add_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) {
  r[0] = ld(a, 0) + ld(b, 0);
  r[1] = ld(a, 1) + ld(b, 1);
  r[2] = ld(a, 2) + ld(b, 2);
  r[3] = ld(a, 3) + ld(b, 3);
  r[4] = ld(a, 4) + ld(b, 4);
  r[5] = ld(a, 5) + ld(b, 5);
  r[6] = ld(a, 6) + ld(b, 6);
  r[7] = ld(a, 7) + ld(b, 7);
  r[8] = ld(a, 8) + ld(b, 8);
}

/* r = a + 2 p - b limb by limb; b tight, so below the limbs of 2 p; r has the magnitude of a plus 2. */
FASTP_LAYER void fastp521_fe_sub_portable(uint64_t r[9], const uint64_t a[9], const uint64_t b[9]) {
  r[0] = (ld(a, 0) + 0x7fffffffffffffe) - ld(b, 0);
  r[1] = (ld(a, 1) + 0x7fffffffffffffe) - ld(b, 1);
  r[2] = (ld(a, 2) + 0x7fffffffffffffe) - ld(b, 2);
  r[3] = (ld(a, 3) + 0x7fffffffffffffe) - ld(b, 3);
  r[4] = (ld(a, 4) + 0x7fffffffffffffe) - ld(b, 4);
  r[5] = (ld(a, 5) + 0x7fffffffffffffe) - ld(b, 5);
  r[6] = (ld(a, 6) + 0x7fffffffffffffe) - ld(b, 6);
  r[7] = (ld(a, 7) + 0x7fffffffffffffe) - ld(b, 7);
  r[8] = (ld(a, 8) + 0x3fffffffffffffe) - ld(b, 8);
}

/* r = a; a loose, r tight. Each limb passes its excess to the next, and limb 8 to limb 0, all at once. */
FASTP_LAYER void fastp521_fe_tighten_portable(uint64_t r[9], const uint64_t a[9]) {
  u64 a0 = ld(a, 0);
  u64 a1 = ld(a, 1);
  u64 a2 = ld(a, 2);
  u64 a3 = ld(a, 3);
  u64 a4 = ld(a, 4);
  u64 a5 = ld(a, 5);
  u64 a6 = ld(a, 6);
  u64 a7 = ld(a, 7);
  u64 a8 = ld(a, 8);
  r[0] = (a0 & 0x3ffffffffffffff) + (a8 >> 57);
  r[1] = (a1 & 0x3ffffffffffffff) + (a0 >> 58);
  r[2] = (a2 & 0x3ffffffffffffff) + (a1 >> 58);
  r[3] = (a3 & 0x3ffffffffffffff) + (a2 >> 58);
  r[4] = (a4 & 0x3ffffffffffffff) + (a3 >> 58);
  r[5] = (a5 & 0x3ffffffffffffff) + (a4 >> 58);
  r[6] = (a6 & 0x3ffffffffffffff) + (a5 >> 58);
  r[7] = (a7 & 0x3ffffffffffffff) + (a6 >> 58);
  r[8] = (a8 & 0x1ffffffffffffff) + (a7 >> 58);
}

/* w = a mod p in words; a loose. One chain of carries, then the limbs packed into words v; v + 1 has bit 521 set
 * exactly if v >= p, and is then v - p without that bit. */
FASTP_LAYER void fastp521_fe_to_words_portable(uint64_t w[9], const uint64_t a[9]) {
  hold(w);
  u64 a0 = ld(a, 0);
  u64 a1 = ld(a, 1);
  u64 a2 = ld(a, 2);
  u64 a3 = ld(a, 3);
  u64 a4 = ld(a, 4);
  u64 a5 = ld(a, 5);
  u64 a6 = ld(a, 6);
  u64 a7 = ld(a, 7);
  u64 a8 = ld(a, 8);
  u64 t0 = a0 + (a8 >> 57);
  u64 t1 = a1 + (t0 >> 58);
  u64 t2 = t1 & 0x3ffffffffffffff;
  u64 t3 = a2 + (t1 >> 58);
  u64 t4 = t3 & 0x3ffffffffffffff;
  u64 t5 = a3 + (t3 >> 58);
  u64 t6 = t5 & 0x3ffffffffffffff;
  u64 t7 = a4 + (t5 >> 58);
  u64 t8 = t7 & 0x3ffffffffffffff;
  u64 t9 = a5 + (t7 >> 58);
  u64 t10 = t9 & 0x3ffffffffffffff;
  u64 t11 = a6 + (t9 >> 58);
  u64 t12 = t11 & 0x3ffffffffffffff;
  u64 t13 = a7 + (t11 >> 58);
  u64 t14 = t13 & 0x3ffffffffffffff;
  u64 t15 = (a8 & 0x1ffffffffffffff) + (t13 >> 58);
  /* the limbs no longer overlap, and their value v is below 2 p */
  u64 t16 = (t0 & 0x3ffffffffffffff) | (t2 << 58);
  u64 t17 = (t2 >> 6) | (t4 << 52);
  u64 t18 = (t4 >> 12) | (t6 << 46);
  u64 t19 = (t6 >> 18) | (t8 << 40);
  u64 t20 = (t8 >> 24) | (t10 << 34);
  u64 t21 = (t10 >> 30) | (t12 << 28);
  u64 t22 = (t12 >> 36) | (t14 << 22);
  u64 t23 = (t14 >> 42) | (t15 << 16);
  u64 t24 = t15 >> 48;
  carry c24 = 0;
  u64 t25, t26, t27, t28, t29, t30;
  adds6(&c24, &t25, t16, 1, &t26, t17, 0, &t27, t18, 0, &t28, t19, 0, &t29, t20, 0, &t30, t21, 0);
  u64 t31, t32;
  adds2(&c24, &t31, t22, 0, &t32, t23, 0);
  u64 t33 = addc(&c24, t24, 0);
  u64 t34 = bit_mask(t33, 9);
  take(w);
  w[0] = choose(t34, t25, t16);
  w[1] = choose(t34, t26, t17);
  w[2] = choose(t34, t27, t18);
  w[3] = choose(t34, t28, t19);
  w[4] = choose(t34, t29, t20);
  w[5] = choose(t34, t30, t21);
  w[6] = choose(t34, t31, t22);
  w[7] = choose(t34, t32, t23);
  w[8] = choose(t34, t33 & 511, t24);
}

/* r = w mod 2^521, limbs below 2^58 (limb 8: 2^57). */
FASTP_LAYER void fastp521_fe_from_words_portable(uint64_t r[9], const uint64_t w[9]) {
  u64 w0 = ld(w, 0);
  u64 w1 = ld(w, 1);
  u64 w2 = ld(w, 2);
  u64 w3 = ld(w, 3);
  u64 w4 = ld(w, 4);
  u64 w5 = ld(w, 5);
  u64 w6 = ld(w, 6);
  u64 w7 = ld(w, 7);
  u64 w8 = ld(w, 8);
  r[0] = w0 & 0x3ffffffffffffff;
  r[1] = shrd(w0, w1, 58) & 0x3ffffffffffffff;
  r[2] = shrd(w1, w2, 52) & 0x3ffffffffffffff;
  r[3] = shrd(w2, w3, 46) & 0x3ffffffffffffff;
  r[4] = shrd(w3, w4, 40) & 0x3ffffffffffffff;
  r[5] = shrd(w4, w5, 34) & 0x3ffffffffffffff;
  r[6] = shrd(w5, w6, 28) & 0x3ffffffffffffff;
  r[7] = shrd(w6, w7, 22) & 0x3ffffffffffffff;
  r[8] = shrd(w7, w8, 16) & 0x1ffffffffffffff;
}

/* The mask of a = 0 mod p; a loose. */
FASTP_LAYER uint64_t fastp521_fe_is_zero_portable(const uint64_t a[9]) {
  room(w, 9);
  hold(w);
  fastp521_fe_to_words_portable(w, a);
  take(w);
  u64 w0 = ld(w, 0);
  u64 w1 = ld(w, 1);
  u64 w2 = ld(w, 2);
  u64 w3 = ld(w, 3);
  u64 w4 = ld(w, 4);
  u64 w5 = ld(w, 5);
  u64 w6 = ld(w, 6);
  u64 w7 = ld(w, 7);
  u64 w8 = ld(w, 8);
  return is_zero(w0 | w1 | w2 | w3 | w4 | w5 | w6 | w7 | w8);
}

/* w = the big-endian number b. */
FASTP_LAYER void fastp521_words_from_bytes_portable(uint64_t w[9], const uint8_t b[66]) {
  u64 t0 = load_be64(&b[50]);
  u64 t1 = load_be64(&b[42]);
  u64 t2 = load_be64(&b[34]);
  u64 t3 = load_be64(&b[26]);
  u64 t4 = load_be64(&b[18]);
  u64 t5 = load_be64(&b[10]);
  u64 t6 = load_be64(&b[2]);
  u64 t7 = ((u64)b[0] << 8) | (u64)b[1];
  w[0] = load_be64(&b[58]);
  w[1] = t0;
  w[2] = t1;
  w[3] = t2;
  w[4] = t3;
  w[5] = t4;
  w[6] = t5;
  w[7] = t6;
  w[8] = t7;
}

/* b = w in big-endian bytes under the mask, else zeros; w fits the length of b. */
FASTP_LAYER void fastp521_words_to_bytes_portable(uint8_t b[66], const uint64_t w[9], uint64_t mask) {
  u64 w0 = ld(w, 0);
  u64 w1 = ld(w, 1);
  u64 w2 = ld(w, 2);
  u64 w3 = ld(w, 3);
  u64 w4 = ld(w, 4);
  u64 w5 = ld(w, 5);
  u64 w6 = ld(w, 6);
  u64 w7 = ld(w, 7);
  u64 w8 = ld(w, 8);
  u64 t0 = w8 & mask;
  store_be64(&b[58], w0 & mask);
  store_be64(&b[50], w1 & mask);
  store_be64(&b[42], w2 & mask);
  store_be64(&b[34], w3 & mask);
  store_be64(&b[26], w4 & mask);
  store_be64(&b[18], w5 & mask);
  store_be64(&b[10], w6 & mask);
  store_be64(&b[2], w7 & mask);
  b[0] = (u8)((t0 >> 8) & 255);
  b[1] = (u8)(t0 & 255);
}
