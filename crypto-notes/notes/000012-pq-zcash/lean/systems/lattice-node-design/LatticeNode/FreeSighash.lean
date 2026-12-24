import LatticeNode.RationalHash
import LatticeNode.Main
/-! An example over the rationals with an injective hash. Without Ledger.Bound the sighash is a free word, and
two accepted ledgers pay different payees under one sighash (m_is_free). -/
set_option linter.unusedSimpArgs false
namespace LatticeNode
namespace TheftInstance
open Polynomial
theorem h_iff {t l t' l'} : h t l = h t' l' ↔ t = t' ∧ l = l' := ⟨h_inj, by rintro ⟨rfl, rfl⟩; rfl⟩
noncomputable section
def jkey : ℕ → ℚ := fun i => if i < 3 then h .kd [(i : ℚ)] else 0
def jn0 : ℚ := h .kn [jkey 0, jkey 1, jkey 2, 0]
def jnz : ℚ := h .kn [0, 0, 0, 0]
def jkr : ℚ := h .kn [jn0, jnz, jnz, jnz]
def jak : ℚ := h .pol [5, ((2 : ℕ) : ℚ), jkr, 0]
def jow : ℚ := h .ow [jak, 2]
def jpk : ℚ := h .pk [jow, 3]
def jcm : ℚ := h .cm [4, jpk, ((7 : ℕ) : ℚ), h .mint []]
def jmk : ℚ := h .mk [4 + 3, 2, jcm, ((0 : ℕ) : ℚ)]
def jn : Note ℚ := ⟨4, 2, jak, 3, h .mint [], jow, jpk, jcm, jmk, 7, 0⟩
def jth : ℚ := h .th [0, ((4223 : ℕ) : ℚ)]
def ja : ℚ := h .sp [jth, jmk, jak, ((7 : ℕ) : ℚ)]
def jfo : ℚ := h .fo [0, jpk, ((1 : ℕ) : ℚ), ((4159 : ℕ) : ℚ) + ((64 : ℕ) : ℚ)]
def jaF : ℚ := h .fs [0, jfo, jak, ((4 : ℕ) : ℚ)]
def jcF : ℚ := h .cm [0, jpk, ((4 - 1 : ℕ) : ℚ), jaF]
def jp1 : ℚ := h .pad [1, jak]
def jp2 : ℚ := h .pad [2, jak]
def jq2 : ℚ := h .cm [12, 0, ((0 : ℕ) : ℚ), jp2]
def ja2 : ℚ := h .ou [2, jq2, jak, ((0 : ℕ) : ℚ)]
def jq1 : ℚ := h .cm [11, 21, ((3 : ℕ) : ℚ), jp1]
def ja1 : ℚ := h .ou [1, jq1, jak, ((3 : ℕ) : ℚ)]
def jL : ℕ → ℚ := fun i => if i = 0 then ja else if i = 1 then ja1 else if i = 2 then ja2 else if i = 3 then jaF else 0
def jo : ℕ → Opn ℚ := fun i => if i = 0 then ⟨.sp, jth, jmk, jak, (7 : ℕ)⟩ else if i = 1 then ⟨.ou, 1, jq1, jak, (3 : ℕ)⟩
  else if i = 2 then ⟨.ou, 2, jq2, jak, (0 : ℕ)⟩ else ⟨.fs, 0, jfo, jak, (4 : ℕ)⟩
def jD : ℚ := h .D [h .D [0, jL 0, jL 1, jL 2], jL 3, jL 4, jL 5]
/-- the sighash word, here a hash of the list digest -/
def jsh : ℚ := h (.x 3) [jD]
def jmsg : ℚ := h .msg [jsh, ∑ i ∈ Finset.range 4, 2^i, 0, 0]
def E1 : Env ℚ where
  H := h
  Q := fun _ _ => True
  nocoll := fun _ _ _ _ _ _ e => h_inj e
  cast := fun _ _ _ _ e => by exact_mod_cast e
  Named := fun nm S => ∃ l, nm = h (.x 0) l ∧ S = lin l
  named_fn := by rintro _ _ _ ⟨l, rfl, rfl⟩ ⟨l', e, rfl⟩; rw [(h_inj e).2]
  Sig := fun a k p m => k = jkey 2 ∨ (a = 5 ∧ k = jkey 0 ∧ p = jak ∧ m = jmsg)
  EL := 4096
  EL_pos := by decide
theorem hz (t l) : E1.Hs t l (h t l) := ⟨trivial, rfl⟩
theorem H1 : Hyp E1 (-1) where
  ns := by rintro ⟨r, e⟩; nlinarith [mul_self_nonneg r]
  name_node := by rintro _ _ l ⟨l', rfl, _⟩ e; cases (h_inj e.2).1
theorem D1 : Dead E1 0 := ⟨by rintro _ ⟨l, e, _⟩; exact h_ne _ _ e.symm, fun l e => h_ne _ _ e.2⟩
theorem jpath (i : ℕ) (hi : i < 16) : E1.KPath jkr i (jkey i) := by
  refine ⟨[jn0, jnz, jnz, jnz], if i < 4 then [jkey 0, jkey 1, jkey 2, 0] else [0, 0, 0, 0], hz _ _, ?_, ?_⟩ <;>
    interval_cases i <;> first | exact hz _ _ | rfl
theorem jkey_ne {i : ℕ} (hi : i < 3) : jkey i ≠ 0 := by simp only [jkey, hi, ite_true]; exact h_ne _ _
def jt0 : ℚ := E1.nfv jmk (4159 / E1.EL)
def jt1 : ℚ := E1.nfv jmk (4159 / E1.EL + 1)
def jd : ℚ := h .dg [ja, jt0, jt1, ((4159 : ℕ) : ℚ)]
def je1 : ℚ := h .dg [ja1, jq1, jp1, ((4159 : ℕ) : ℚ)]
def je2 : ℚ := h .dg [ja2, jq2, jp2, ((4159 : ℕ) : ℚ)]
def jf : ℚ := h .fee [jaF, ((1 : ℕ) : ℚ), jcF, ((4159 : ℕ) : ℚ)]
def jb : ℚ := h .bd [jsh, jD, ((0 : ℤ) : ℚ), ((4 : ℕ) : ℚ)]
def jm0 : ℚ := h (.x 0) [jcm]
def jm1 : ℚ := h (.x 0) [jt0, jq1, jq2, jcF]
def jc1 : ℚ := h .st [h .op [0], 0, jm0, 0]
def jT : ℚ := h .ec [0, 0, jc1, h .leaf [0, jm0]]
def janc : ℚ := h .ep [0, 1, jT, 0, jm0, 0, 0, 0]
def K1 : Chain E1 where
  len := 3
  tick := fun k => if k = 0 then .st 0 jm0 0 [jcm] else if k = 1 then
    .ep 1 (fun i => if i = 0 then jm0 else 0) 0 else .st 1 jm1 0 [jt0, jq1, jq2, jcF]
  anc := fun k => if 2 ≤ k then janc else 0
  side := fun j k => if j = 0 ∧ k ≠ 0 then jc1 else h .op [0]
  T := fun j => if j = 0 then 0 else jT
  cl := fun k j => k = 1 ∧ j = 0
  gen := fun l e => h_ne _ _ e.2
  Tg := 0
  genT := fun l e => h_ne _ _ e.2
  linkS := by
    intro k e nm lh c hk ht
    interval_cases k <;> simp at ht <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := ht <;>
      exact ⟨rfl, by norm_num, _, rfl, rfl⟩
  linkE := by
    intro k n r w hk ht
    interval_cases k <;> simp at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    refine ⟨by simpa [janc] using hz .ep [0, 1, jT, 0, jm0, 0, 0, 0], ?_, ?_⟩
    · rintro i (rfl | rfl)
      · exact Or.inr ⟨1, 0, le_refl _, rfl, rfl, rfl⟩
      · exact Or.inl (fun l e => h_ne _ _ e.2)
    · intro i hi
      interval_cases i
      · exact .leaf ⟨0, 0, _, _, by norm_num, rfl, rfl⟩ ⟨_, rfl, rfl⟩
      · exact .dead D1.1 D1.2
      · exact .dead D1.1 D1.2
  close := by
    rintro k j ⟨rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, ⟨_, 0, jm0, by simpa [jT] using hz .ec [0, 0, jc1, h .leaf [0, jm0]], hz _ _,
      .leaf ⟨0, _, _, by norm_num, rfl⟩ ⟨_, rfl, rfl⟩⟩, by simpa using hz .op [0]⟩
  sideS := by
    rintro b j k nm lh c ⟨rfl, rfl⟩ hk ht
    interval_cases k <;> simp at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨by norm_num, by simpa [jc1] using hz .st [h .op [0], 0, jm0, 0]⟩
  sideK := by
    intro j k hk ht
    interval_cases k
    · have : j ≠ 0 := by rintro rfl; exact ht _ _ _ rfl
      simp [this]
    · simp
    · simp
  order := by rintro k j ⟨rfl, rfl⟩; exact Or.inl (fun l e => h_ne _ _ e.2)

theorem m7 : 7 ≤ MAXM := by decide
theorem jDch : E1.DCh 0 jL 2 jD := .succ (.succ .zero (hz _ _)) (hz _ _)
theorem jnew : NewSpend E1 janc jd :=
  ⟨((0 : ℕ) : ℚ), 0, 1, jT, 0, 0, jm0, fun i => if i = 0 then jm0 else 0, _, 4159, 0, jn,
    ⟨ja, jt0, jt1, 4223, hz _ _, hz _ _, hz _ _, hz _ _, hz _ _, m7,
      ⟨jth, 0, hz _ _, hz _ _⟩, by norm_num, by norm_num, by norm_num, hz _ _, hz _ _⟩,
    ⟨_, rfl, rfl⟩, lin_root.mpr (by simp [jn]), hz _ _, by norm_num, by simp, .stop, Or.inr (by simp [E1])⟩
theorem jfee : FreeStep E1 jf :=
  .fee ⟨jaF, jcF, ((4159 : ℕ) : ℚ), jak, 1, 1, 4, hz _ _, 0, 0, jpk, jfo, ⟨64, by norm_num, hz _ _⟩, hz _ _, hz _ _,
    le_rfl, by norm_num, by decide⟩
theorem jor1 : E1.OutRel ja1 jq1 jp1 jak 3 := ⟨1, 1, _, _, hz _ _, hz _ _, hz _ _, by decide⟩
theorem jou1 : FreeStep E1 je1 := .out ⟨_, _, _, _, jak, 3, hz _ _, jor1⟩
theorem jou2 : FreeStep E1 je2 := .out ⟨_, _, _, _, jak, 0, hz _ _, 2, 2, _, _, hz _ _, hz _ _, hz _ _, by decide⟩
theorem jbun : FreeStep E1 jb := by
  have ok : E1.OKd jmsg [] jak 0 3 := by
    have s0 := Env.OKd.start (E := E1) (msg := jmsg) (l := []) (ak := jak) (t := ((2 : ℕ) : ℚ)) (i := 0)
      ⟨5, jkr, 0, jkey 0, by norm_num, hz _ _, jkey_ne (by norm_num), jpath 0 (by norm_num),
        Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩ (by simp)
    have s2 := s0.more (t := ((2 : ℕ) : ℚ)) (i := 2)
      ⟨5, jkr, 0, jkey 2, by norm_num, hz _ _, jkey_ne (by norm_num), jpath 2 (by norm_num), Or.inl rfl⟩ (by norm_num)
    have e : ((2 : ℕ) : ℚ) - 1 - 1 = 0 := by norm_num
    rwa [e] at s2
  refine .join (n := 4) (o := jo) (m := jsh) (com := 0) (flo := 0) (by norm_num) ok (hz _ _) jDch ?_ ?_
  · intro i hi
    interval_cases i <;> exact ⟨hz _ _, h_ne _ _, Or.inl rfl⟩
  · have : ∑ i ∈ Finset.range 4, (jo i).val = ((0 : ℤ) : ℚ) := by simp [Finset.sum_range_succ, jo, Opn.val]; norm_num
    rw [this]; exact hz _ _
/-- proof part at the anchor, authority and fee anchor-free, joined by Merge -/
theorem jstamp : Stamp E1 (-1) janc (lin [jd] * lin [jf, jb, je1, je2]) := by
  refine .merge (a1 := janc) (a2 := 0)
    (.flush (.base (rs := [jd]) (fun r hr => Or.inr ?_)) (fun r hr => ⟨hr, ?_⟩)) (.free fun r hr => ?_)
    (by simp) (by simp)
  · rw [List.mem_singleton.mp hr]; exact Or.inr ⟨h_ne _ _, Or.inr jnew⟩
  · rw [List.mem_singleton.mp hr]; exact h_ne _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [jfee, jbun, jou1, jou2]
theorem jcov {r} (hr : r = jd ∨ r = jf ∨ r = jb ∨ r = je1 ∨ r = je2) : K1.Covers (-1) 2 r := by
  refine ⟨janc, _, jstamp, ⟨by simp [K1], by simp [K1]⟩, ?_⟩
  rw [eval_mul, mul_eq_zero, lin_root, lin_root]; simpa using hr
def jg0 : ℕ → ℚ := fun i => if i = 0 then jt0 else if i = 1 then jq1 else jq2
def jg1 : ℕ → ℚ := fun i => if i = 0 then jt1 else if i = 1 then jp1 else jp2
def jb0 : Bun ℚ := { mint := true, n := 0, L := jL, tg0 := jL, tg1 := jL, cmF := jcm, m := 0, fee := 0, x := 4095, t := 4095, vbal := -7 }
def jb1 : Bun ℚ := { mint := false, n := 3, L := jL, tg0 := jg0, tg1 := jg1, cmF := jcF, m := jsh, fee := 1, x := 4159, t := 4100, vbal := 0 }
def A1 : Accepted K1 (-1) where
  N := 2
  B := fun k => if k = 0 then jb0 else jb1
  G := 128
  Anc := fun k P => k = 1 ∧ P = 2
  G_le := by simp [E1]
  n_le := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  x_lt := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  live := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  mono := fun k k' a b => by interval_cases k' <;> interval_cases k <;> simp [jb0, jb1]
  fee_le := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  vbal_le := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  rootD := fun k i hk hi => by
    interval_cases k
    · simp [jb0] at hi
    · have : i < 3 := hi
      interval_cases i
      · exact ⟨jd, 2, ⟨rfl, rfl⟩, hz _ _, jcov (by simp)⟩
      · exact ⟨je1, 2, ⟨rfl, rfl⟩, hz _ _, jcov (by simp)⟩
      · exact ⟨je2, 2, ⟨rfl, rfl⟩, hz _ _, jcov (by simp)⟩
  rootF := fun k hk hm => by
    interval_cases k
    · simp [jb0] at hm
    · exact ⟨jf, 2, hz _ _, jcov (Or.inr (Or.inl rfl))⟩
  rootB := fun k hk hm => by
    interval_cases k
    · simp [jb0] at hm
    · exact ⟨jD, jb, 2, jDch, hz _ _, jcov (by simp)⟩
  mintOK := fun k hk hm => by
    interval_cases k
    · exact ⟨rfl, 4, jpk, _, [], 7, hz .mint [], hz _ _, m7, by simp [jb0]⟩
    · simp [jb1] at hm
  fwdW := fun k i k' i' hk hi hi' c _ => by
    have : k ≤ k' := by unfold Lt2 at c; omega
    interval_cases k' <;> interval_cases k <;> simp [jb0, jb1, Lt2] at hi hi' c
    · omega
    · subst hi; interval_cases i' <;> simp [jb0, jb1, Bun.base, Bun.fwd, jg0, jg1, jt0, jt1, Env.nfv, E1, jcm, jq1, jq2, jp1, jp2, jcF, h_iff]
    · interval_cases i' <;> interval_cases i <;> simp [jb0, jb1, Bun.base, Bun.fwd, jg0, jg1, jt0, jt1, Env.nfv, E1, jcm, jq1, jq2, jp1, jp2, jcF, h_iff]
  baseW := fun k i k' i' hk hi hi' c _ => by
    have : k ≤ k' := by unfold Lt2 at c; omega
    interval_cases k' <;> interval_cases k <;> simp [jb0, jb1, Lt2] at hi hi' c
    interval_cases i' <;> interval_cases i <;> simp [jb0, jb1, Bun.base, Bun.fwd, jg0, jg1, jt0, jt1, Env.nfv, E1, jcm, jq1, jq2, jp1, jp2, jcF, h_iff]
def F1 : Filing K1 (A1.ledger H1) where
  occ := fun q => if q = 0 then [(0,0)] else if q = 2 then [(1,0),(1,1),(1,2),(1,3)] else []
  cont := by
    intro q j nm lh c hq ht
    have : q < 3 := hq
    interval_cases q <;> simp [K1] at ht <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := ht <;>
      simp [Accepted.ledger, A1, jb0, jb1, Bun.base, Ledger.e, E1, jg0]
  once := by
    intro q q' o a b c d
    have a : q < 3 := a
    have b : q' < 3 := b
    interval_cases q <;> interval_cases q' <;> simp at c d ⊢ <;> subst_vars <;> simp at *
  all := by
    intro k i hk hi
    have h1 : k < 2 := hk
    interval_cases k
    · obtain rfl : i = 0 := by simpa [Accepted.ledger, A1, jb0] using hi
      exact ⟨0, jm0, 0, [jcm], by simp [K1], by simp [K1, Ledger.e, Accepted.ledger, A1, jb0, E1], by simp⟩
    · have : i ≤ 3 := by simpa [Accepted.ledger, A1, jb1] using hi
      exact ⟨2, jm1, 0, [jt0, jq1, jq2, jcF], by simp [K1], by simp [K1, Ledger.e, Accepted.ledger, A1, jb1, E1],
        by interval_cases i <;> simp⟩
  before := by
    rintro k P q o _ ⟨rfl, rfl⟩ hq _ ho
    interval_cases q <;> simp at ho
    simp [ho]
end
theorem jok : E1.NoteOK jn := ⟨hz _ _, hz _ _, hz _ _, hz _ _, m7⟩
theorem jsp : (A1.ledger H1).Sp 1 0 jn := by
  refine ⟨2, 4223, ⟨rfl, rfl⟩, ⟨jok,
    ⟨jth, 0, hz _ _, hz _ _⟩, by simp [Accepted.ledger, A1, jb1], by simp [Accepted.ledger, A1, jb1], by norm_num, hz _ _, hz _ _, Nat.zero_le _⟩,
    ⟨0, jm0, 0, [jcm], by norm_num, by simp [K1], rfl, by simp [jn]⟩, ?_⟩
  intro j _ hj
  simp [Accepted.ledger, A1, jb1, E1] at hj
end TheftInstance
namespace FreeSighashInstance
open Polynomial
open TheftInstance (h_iff jkey jkr jak jcm jmk jpk jn jth ja jfo jaF jcF jp1 jp2 jq2 ja2 jsh jmsg E1 hz H1 D1 jpath jkey_ne jt0 jt1 jok)
noncomputable section
def jq1 : ℚ := h .cm [11, 22, ((3 : ℕ) : ℚ), jp1]
def ja1 : ℚ := h .ou [1, jq1, jak, ((3 : ℕ) : ℚ)]
def jL : ℕ → ℚ := fun i => if i = 0 then ja else if i = 1 then ja1 else if i = 2 then ja2 else if i = 3 then jaF else 0
def jo : ℕ → Opn ℚ := fun i => if i = 0 then ⟨.sp, jth, jmk, jak, (7 : ℕ)⟩ else if i = 1 then ⟨.ou, 1, jq1, jak, (3 : ℕ)⟩
  else if i = 2 then ⟨.ou, 2, jq2, jak, (0 : ℕ)⟩ else ⟨.fs, 0, jfo, jak, (4 : ℕ)⟩
def jD : ℚ := h .D [h .D [0, jL 0, jL 1, jL 2], jL 3, jL 4, jL 5]
def jd : ℚ := h .dg [ja, jt0, jt1, ((4159 : ℕ) : ℚ)]
def je1 : ℚ := h .dg [ja1, jq1, jp1, ((4159 : ℕ) : ℚ)]
def je2 : ℚ := h .dg [ja2, jq2, jp2, ((4159 : ℕ) : ℚ)]
def jf : ℚ := h .fee [jaF, ((1 : ℕ) : ℚ), jcF, ((4159 : ℕ) : ℚ)]
def jb : ℚ := h .bd [jsh, jD, ((0 : ℤ) : ℚ), ((4 : ℕ) : ℚ)]
def jm0 : ℚ := h (.x 0) [jcm]
def jm1 : ℚ := h (.x 0) [jt0, jq1, jq2, jcF]
def jc1 : ℚ := h .st [h .op [0], 0, jm0, 0]
def jT : ℚ := h .ec [0, 0, jc1, h .leaf [0, jm0]]
def janc : ℚ := h .ep [0, 1, jT, 0, jm0, 0, 0, 0]
def K1 : Chain E1 where
  len := 3
  tick := fun k => if k = 0 then .st 0 jm0 0 [jcm] else if k = 1 then
    .ep 1 (fun i => if i = 0 then jm0 else 0) 0 else .st 1 jm1 0 [jt0, jq1, jq2, jcF]
  anc := fun k => if 2 ≤ k then janc else 0
  side := fun j k => if j = 0 ∧ k ≠ 0 then jc1 else h .op [0]
  T := fun j => if j = 0 then 0 else jT
  cl := fun k j => k = 1 ∧ j = 0
  gen := fun l e => h_ne _ _ e.2
  Tg := 0
  genT := fun l e => h_ne _ _ e.2
  linkS := by
    intro k e nm lh c hk ht
    interval_cases k <;> simp at ht <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := ht <;>
      exact ⟨rfl, by norm_num, _, rfl, rfl⟩
  linkE := by
    intro k n r w hk ht
    interval_cases k <;> simp at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    refine ⟨by simpa [janc] using hz .ep [0, 1, jT, 0, jm0, 0, 0, 0], ?_, ?_⟩
    · rintro i (rfl | rfl)
      · exact Or.inr ⟨1, 0, le_refl _, rfl, rfl, rfl⟩
      · exact Or.inl (fun l e => h_ne _ _ e.2)
    · intro i hi
      interval_cases i
      · exact .leaf ⟨0, 0, _, _, by norm_num, rfl, rfl⟩ ⟨_, rfl, rfl⟩
      · exact .dead D1.1 D1.2
      · exact .dead D1.1 D1.2
  close := by
    rintro k j ⟨rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, ⟨_, 0, jm0, by simpa [jT] using hz .ec [0, 0, jc1, h .leaf [0, jm0]], hz _ _,
      .leaf ⟨0, _, _, by norm_num, rfl⟩ ⟨_, rfl, rfl⟩⟩, by simpa using hz .op [0]⟩
  sideS := by
    rintro b j k nm lh c ⟨rfl, rfl⟩ hk ht
    interval_cases k <;> simp at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨by norm_num, by simpa [jc1] using hz .st [h .op [0], 0, jm0, 0]⟩
  sideK := by
    intro j k hk ht
    interval_cases k
    · have : j ≠ 0 := by rintro rfl; exact ht _ _ _ rfl
      simp [this]
    · simp
    · simp
  order := by rintro k j ⟨rfl, rfl⟩; exact Or.inl (fun l e => h_ne _ _ e.2)

theorem m7 : 7 ≤ MAXM := by decide
theorem jDch : E1.DCh 0 jL 2 jD := .succ (.succ .zero (hz _ _)) (hz _ _)
theorem jnew : NewSpend E1 janc jd :=
  ⟨((0 : ℕ) : ℚ), 0, 1, jT, 0, 0, jm0, fun i => if i = 0 then jm0 else 0, _, 4159, 0, jn,
    ⟨ja, jt0, jt1, 4223, hz _ _, hz _ _, hz _ _, hz _ _, hz _ _, m7,
      ⟨jth, 0, hz _ _, hz _ _⟩, by norm_num, by norm_num, by norm_num, hz _ _, hz _ _⟩,
    ⟨_, rfl, rfl⟩, lin_root.mpr (by simp [jn]), hz _ _, by norm_num, by simp, .stop, Or.inr (by simp [E1])⟩
theorem jfee : FreeStep E1 jf :=
  .fee ⟨jaF, jcF, ((4159 : ℕ) : ℚ), jak, 1, 1, 4, hz _ _, 0, 0, jpk, jfo, ⟨64, by norm_num, hz _ _⟩, hz _ _, hz _ _,
    le_rfl, by norm_num, by decide⟩
theorem jor1 : E1.OutRel ja1 jq1 jp1 jak 3 := ⟨1, 1, _, _, hz _ _, hz _ _, hz _ _, by decide⟩
theorem jou1 : FreeStep E1 je1 := .out ⟨_, _, _, _, jak, 3, hz _ _, jor1⟩
theorem jou2 : FreeStep E1 je2 := .out ⟨_, _, _, _, jak, 0, hz _ _, 2, 2, _, _, hz _ _, hz _ _, hz _ _, by decide⟩
theorem jbun : FreeStep E1 jb := by
  have ok : E1.OKd jmsg [] jak 0 3 := by
    have s0 := Env.OKd.start (E := E1) (msg := jmsg) (l := []) (ak := jak) (t := ((2 : ℕ) : ℚ)) (i := 0)
      ⟨5, jkr, 0, jkey 0, by norm_num, hz _ _, jkey_ne (by norm_num), jpath 0 (by norm_num),
        Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩ (by simp)
    have s2 := s0.more (t := ((2 : ℕ) : ℚ)) (i := 2)
      ⟨5, jkr, 0, jkey 2, by norm_num, hz _ _, jkey_ne (by norm_num), jpath 2 (by norm_num), Or.inl rfl⟩ (by norm_num)
    have e : ((2 : ℕ) : ℚ) - 1 - 1 = 0 := by norm_num
    rwa [e] at s2
  refine .join (n := 4) (o := jo) (m := jsh) (com := 0) (flo := 0) (by norm_num) ok (hz _ _) jDch ?_ ?_
  · intro i hi
    interval_cases i <;> exact ⟨hz _ _, h_ne _ _, Or.inl rfl⟩
  · have : ∑ i ∈ Finset.range 4, (jo i).val = ((0 : ℤ) : ℚ) := by simp [Finset.sum_range_succ, jo, Opn.val]; norm_num
    rw [this]; exact hz _ _
/-- proof part at the anchor, authority and fee anchor-free, joined by Merge -/
theorem jstamp : Stamp E1 (-1) janc (lin [jd] * lin [jf, jb, je1, je2]) := by
  refine .merge (a1 := janc) (a2 := 0)
    (.flush (.base (rs := [jd]) (fun r hr => Or.inr ?_)) (fun r hr => ⟨hr, ?_⟩)) (.free fun r hr => ?_)
    (by simp) (by simp)
  · rw [List.mem_singleton.mp hr]; exact Or.inr ⟨h_ne _ _, Or.inr jnew⟩
  · rw [List.mem_singleton.mp hr]; exact h_ne _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [jfee, jbun, jou1, jou2]
theorem jcov {r} (hr : r = jd ∨ r = jf ∨ r = jb ∨ r = je1 ∨ r = je2) : K1.Covers (-1) 2 r := by
  refine ⟨janc, _, jstamp, ⟨by simp [K1], by simp [K1]⟩, ?_⟩
  rw [eval_mul, mul_eq_zero, lin_root, lin_root]; simpa using hr
def jg0 : ℕ → ℚ := fun i => if i = 0 then jt0 else if i = 1 then jq1 else jq2
def jg1 : ℕ → ℚ := fun i => if i = 0 then jt1 else if i = 1 then jp1 else jp2
def jb0 : Bun ℚ := { mint := true, n := 0, L := jL, tg0 := jL, tg1 := jL, cmF := jcm, m := 0, fee := 0, x := 4095, t := 4095, vbal := -7 }
def jb1 : Bun ℚ := { mint := false, n := 3, L := jL, tg0 := jg0, tg1 := jg1, cmF := jcF, m := jsh, fee := 1, x := 4159, t := 4100, vbal := 0 }
def A1 : Accepted K1 (-1) where
  N := 2
  B := fun k => if k = 0 then jb0 else jb1
  G := 128
  Anc := fun k P => k = 1 ∧ P = 2
  G_le := by simp [E1]
  n_le := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  x_lt := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  live := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  mono := fun k k' a b => by interval_cases k' <;> interval_cases k <;> simp [jb0, jb1]
  fee_le := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  vbal_le := fun k hk => by interval_cases k <;> simp [jb0, jb1]
  rootD := fun k i hk hi => by
    interval_cases k
    · simp [jb0] at hi
    · have : i < 3 := hi
      interval_cases i
      · exact ⟨jd, 2, ⟨rfl, rfl⟩, hz _ _, jcov (by simp)⟩
      · exact ⟨je1, 2, ⟨rfl, rfl⟩, hz _ _, jcov (by simp)⟩
      · exact ⟨je2, 2, ⟨rfl, rfl⟩, hz _ _, jcov (by simp)⟩
  rootF := fun k hk hm => by
    interval_cases k
    · simp [jb0] at hm
    · exact ⟨jf, 2, hz _ _, jcov (Or.inr (Or.inl rfl))⟩
  rootB := fun k hk hm => by
    interval_cases k
    · simp [jb0] at hm
    · exact ⟨jD, jb, 2, jDch, hz _ _, jcov (by simp)⟩
  mintOK := fun k hk hm => by
    interval_cases k
    · exact ⟨rfl, 4, jpk, _, [], 7, hz .mint [], hz _ _, m7, by simp [jb0]⟩
    · simp [jb1] at hm
  fwdW := fun k i k' i' hk hi hi' c _ => by
    have : k ≤ k' := by unfold Lt2 at c; omega
    interval_cases k' <;> interval_cases k <;> simp [jb0, jb1, Lt2] at hi hi' c
    · omega
    · subst hi; interval_cases i' <;> simp [jb0, jb1, Bun.base, Bun.fwd, jg0, jg1, jt0, jt1, Env.nfv, E1, jcm, jq1, jq2, jp1, jp2, jcF, h_iff]
    · interval_cases i' <;> interval_cases i <;> simp [jb0, jb1, Bun.base, Bun.fwd, jg0, jg1, jt0, jt1, Env.nfv, E1, jcm, jq1, jq2, jp1, jp2, jcF, h_iff]
  baseW := fun k i k' i' hk hi hi' c _ => by
    have : k ≤ k' := by unfold Lt2 at c; omega
    interval_cases k' <;> interval_cases k <;> simp [jb0, jb1, Lt2] at hi hi' c
    interval_cases i' <;> interval_cases i <;> simp [jb0, jb1, Bun.base, Bun.fwd, jg0, jg1, jt0, jt1, Env.nfv, E1, jcm, jq1, jq2, jp1, jp2, jcF, h_iff]
def F1 : Filing K1 (A1.ledger H1) where
  occ := fun q => if q = 0 then [(0,0)] else if q = 2 then [(1,0),(1,1),(1,2),(1,3)] else []
  cont := by
    intro q j nm lh c hq ht
    have : q < 3 := hq
    interval_cases q <;> simp [K1] at ht <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := ht <;>
      simp [Accepted.ledger, A1, jb0, jb1, Bun.base, Ledger.e, E1, jg0]
  once := by
    intro q q' o a b c d
    have a : q < 3 := a
    have b : q' < 3 := b
    interval_cases q <;> interval_cases q' <;> simp at c d ⊢ <;> subst_vars <;> simp at *
  all := by
    intro k i hk hi
    have h1 : k < 2 := hk
    interval_cases k
    · obtain rfl : i = 0 := by simpa [Accepted.ledger, A1, jb0] using hi
      exact ⟨0, jm0, 0, [jcm], by simp [K1], by simp [K1, Ledger.e, Accepted.ledger, A1, jb0, E1], by simp⟩
    · have : i ≤ 3 := by simpa [Accepted.ledger, A1, jb1] using hi
      exact ⟨2, jm1, 0, [jt0, jq1, jq2, jcF], by simp [K1], by simp [K1, Ledger.e, Accepted.ledger, A1, jb1, E1],
        by interval_cases i <;> simp⟩
  before := by
    rintro k P q o _ ⟨rfl, rfl⟩ hq _ ho
    interval_cases q <;> simp at ho
    simp [ho]
end
theorem jsp : (A1.ledger H1).Sp 1 0 jn := by
  refine ⟨2, 4223, ⟨rfl, rfl⟩, ⟨jok,
    ⟨jth, 0, hz _ _, hz _ _⟩, by simp [Accepted.ledger, A1, jb1], by simp [Accepted.ledger, A1, jb1], by norm_num, hz _ _, hz _ _, Nat.zero_le _⟩,
    ⟨0, jm0, 0, [jcm], by norm_num, by simp [K1], rfl, by simp [jn]⟩, ?_⟩
  intro j _ hj
  simp [Accepted.ledger, A1, jb1, E1] at hj
end FreeSighashInstance
/-- m is a free word. The note's policy is 2-of-3, key 2 signs everything, and the other keys have signed at most one
message. Yet two accepted and filed ledgers spend the note in their second entry, under the same word m,
and pay the output of value 3 to different pk. -/
theorem m_is_free : ∃ (K K' : Chain TheftInstance.E1) (A : Accepted K (-1)) (A' : Accepted K' (-1))
    (_ : Filing K (A.ledger TheftInstance.H1)) (_ : Filing K' (A'.ledger TheftInstance.H1)),
    TheftInstance.E1.Pol TheftInstance.jn.ak 5 2 3 TheftInstance.jkey ∧
    (∀ a k p m, TheftInstance.E1.Sig a k p m → k = TheftInstance.jkey 2 ∨ m = TheftInstance.jmsg) ∧
    (A.ledger TheftInstance.H1).Sp 1 0 TheftInstance.jn ∧ (A'.ledger TheftInstance.H1).Sp 1 0 TheftInstance.jn ∧ (A.B 1).m = (A'.B 1).m ∧
    (∃ a, TheftInstance.E1.Hs .cm [11, 21, ((3 : ℕ) : ℚ), a] ((A.B 1).base 1)) ∧
    (∃ a, TheftInstance.E1.Hs .cm [11, 22, ((3 : ℕ) : ℚ), a] ((A'.B 1).base 1)) ∧
    (A.N = 2 ∧ (A.B 1).mint = false ∧ (A.B 1).n = 3) ∧ (A'.N = 2 ∧ (A'.B 1).mint = false ∧ (A'.B 1).n = 3) ∧
    (A.B 1).base 1 ≠ (A'.B 1).base 1 :=
  ⟨TheftInstance.K1, FreeSighashInstance.K1, TheftInstance.A1, FreeSighashInstance.A1, TheftInstance.F1, FreeSighashInstance.F1,
    ⟨by norm_num, fun i hi => if_neg (by omega), _, 0, TheftInstance.hz _ _, TheftInstance.jpath⟩,
    fun _ _ _ _ h => h.imp_right (·.2.2.2), TheftInstance.jsp, FreeSighashInstance.jsp, rfl, ⟨_, TheftInstance.hz _ _⟩, ⟨_, TheftInstance.hz _ _⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun e => by
      have e : TheftInstance.jq1 = FreeSighashInstance.jq1 := e
      have := (h_inj e).2
      simp at this⟩
#print axioms m_is_free
end LatticeNode
