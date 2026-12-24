import LedgerAccounting
open Finset QueryDatabase
namespace FeedForward

open Classical in
/-- Section B over a finite vector space V, with slopes in its field K. The oracle has inputs X(h), X₁(ξ) and any
others, and the candidates come from any rule that is run before the first query that contains h or ξ. -/
noncomputable def linear {K V U H Dg P : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    [DecidableEq H] [DecidableEq Dg] [DecidableEq P]
    (slope : U → K) (hi : slope.Injective)
    (occ : H ⊕ Dg ⊕ P → H → Prop) (occ' : H ⊕ Dg ⊕ P → Dg → Prop) (ho : ∀ h, occ (.inl h) h)
    (ho' : ∀ d, occ' (.inr (.inl d)) d) (Ext : List ((H ⊕ Dg ⊕ P) × V) → H → Finset (V × U))
    (Ext' : List ((H ⊕ Dg ⊕ P) × V) → Dg → Finset (V × U)) (g gL g' : ℕ)
    (hμ : ∀ l h, ((Ext l h).image Prod.fst).card ≤ g) (hg : ∀ l h, (Ext l h).card ≤ gL)
    (hg' : ∀ l d, (Ext' l d).card ≤ g') : Setting (H ⊕ Dg ⊕ P) V H Dg V U where
  qX := .inl
  q1 d := .inr (.inl d)
  xF x := x
  φ u x := slope u • x
  C := first occ Ext
  C' := first occ' Ext'
  g := g
  gL := gL
  g' := g'
  e := 1 / Fintype.card V
  he := by positivity
  iX := Sum.inl_injective
  i1 := Sum.inr_injective.comp Sum.inl_injective
  sep := by simp
  sC := first_stable _ _ _ ho
  sC' := first_stable _ _ _ ho'
  cμ := first_keeps occ Ext (fun C => (C.image Prod.fst).card ≤ g) hμ
  cC := first_keeps occ Ext (·.card ≤ gL) hg
  cC' := first_keeps occ' Ext' (·.card ≤ g') hg'
  uX := dens_id
  u1 u u' α α' n := by
    have h0 : slope u - slope u' ≠ 0 := sub_ne_zero.mpr (hi.ne n)
    refine (dens_id ((slope u - slope u')⁻¹ • (α' - α))).mono (fun x h => ?_) le_rfl
    rw [eq_inv_smul_iff₀ h0, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, h]

variable {Y X H Dg F U : Type*} [DecidableEq Y] [Fintype X] [AddCommGroup F]

set_option exponentiation.threshold 400 in
/-- The list sizes of Section C at P1, over a field of 2^272 elements. -/
theorem single_P1 (s : Setting Y X H Dg F U) (hg : s.g = 16 * 15) (hL : s.gL = 16 * 15) (h' : s.g' = 15)
    (he : s.e = 1 / 2 ^ 272) : s.γ / 2 * s.e < 1 / 2 ^ 257 := by
  rw [Setting.γ, hg, hL, h', he]; norm_num

def p : ℕ := 2 ^ 64 - 2 ^ 32 + 1

set_option exponentiation.threshold 400 in
/-- The list sizes of Section F at P1, over L^3, for 2^10 slots with 2^10 outputs each. -/
theorem batch_P1 (s : Setting Y X H Dg F U) (hg : s.g = 16 * Nat.choose 19 3) (hL : s.gL = 2 ^ 52 * s.g)
    (h' : s.g' = 2 ^ 20) (he : s.e = 1 / (p : ℝ) ^ 6) : s.γ / 2 * s.e < 1 / 2 ^ 299 := by
  rw [Setting.γ, hL, hg, h', he, show Nat.choose 19 3 = 969 by decide, p]; norm_num

instance : Fact p.Prime := ⟨by
  refine lucas_primality 18446744069414584321 (7 : ZMod 18446744069414584321) (by reduce_mod_char) fun q hq hd => ?_
  rw [show 18446744069414584321 - 1 = 2 ^ 32 * [3, 5, 17, 257, 65537].prod by norm_num] at hd
  rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
    reduce_mod_char; decide
  · obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      (obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqa; reduce_mod_char; decide)⟩

noncomputable instance (q n : ℕ) [Fact q.Prime] : Fintype (GaloisField q n) := Fintype.ofFinite _

abbrev Digest := Fin (2 ^ 256)

/-- Over GF(2^272), with digests of 256 bits, any rules that respect the list sizes give a setting for single_P1. -/
theorem single_sizes {P : Type} [DecidableEq P] (occ occ' ho ho' Ext Ext' hμ hg hg') :
    let s := linear (K := GaloisField 2 272) (V := GaloisField 2 272) (H := Digest) (Dg := Digest) (P := P) id
      Function.injective_id occ occ' ho ho' Ext Ext' (16 * 15) (16 * 15) 15 hμ hg hg'
    s.g = 16 * 15 ∧ s.gL = 16 * 15 ∧ s.g' = 15 ∧ s.e = 1 / 2 ^ 272 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [linear]
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 272 (by norm_num), Nat.cast_pow, Nat.cast_ofNat]

theorem value_injective : (fun v : Fin (2 ^ 52) => ((v : ℕ) : ZMod p)).Injective := fun a b h => by
  have lt : ∀ v : Fin (2 ^ 52), (v : ℕ) < p := fun v => v.2.trans (by norm_num [p])
  exact Fin.ext (by simpa [Nat.mod_eq_of_lt (lt a), Nat.mod_eq_of_lt (lt b)] using (ZMod.natCast_eq_natCast_iff' a b p).mp h)

/-- The same for batch_P1, over L^3 with values below 2^52 as slopes. -/
theorem batch_sizes {P : Type} [DecidableEq P] (occ occ' ho ho' Ext Ext' hμ hg hg') :
    let s := linear (V := Fin 3 → GaloisField p 2) (H := Digest) (Dg := Digest) (P := P) _ value_injective
      occ occ' ho ho' Ext Ext' (16 * Nat.choose 19 3) (2 ^ 52 * (16 * Nat.choose 19 3)) (2 ^ 20) hμ hg hg'
    s.g = 16 * Nat.choose 19 3 ∧ s.gL = 2 ^ 52 * s.g ∧ s.g' = 2 ^ 20 ∧ s.e = 1 / (p : ℝ) ^ 6 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [linear]
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, GaloisField.card p 2 (by norm_num), ← pow_mul]; simp

/-- An extracted ledger without a coincidence, over any finite field: a mint of 5, and then a claim of 5. -/
theorem extracted_exists {K : Type} [Field K] [Fintype K] (χ : K) :
    let s := linear (K := K) (V := K) (H := Unit) (Dg := Unit) (P := Unit) id Function.injective_id (fun _ _ => True)
      (fun _ _ => True) (by simp) (by simp) (fun _ _ => {(0, 1)}) (fun _ _ => {(1, 1)}) 1 1 1 (by simp) (by simp)
      (by simp)
    let l := [(Sum.inr (Sum.inl ()), χ), (Sum.inl (), 1)]
    ¬ s.Coincidence l ∧ ∃ E : Extracted s (fun (c : ℕ) _ => c) l 1 1 1,
      E.iss 0 = 5 ∧ E.ex 0 = 0 ∧ E.c 0 = 5 ∧ E.row 0 = some 0 ∧ E.vi 0 = 5 ∧ E.ti 0 = 1 := by
  intro s l
  refine ⟨by simp [s, l, Setting.Coincidence, Setting.Pad, Setting.Share, Setting.Meet, Rec, linear, lg, first],
    { ti := fun _ => 1, tO := fun _ => 0, iss := fun _ => 5, ex := fun _ => 0, dg := fun _ => (), z := fun _ => χ
      b := fun _ => (1, 1), Z := fun _ => 1 + χ, c := fun _ => 5, nf := fun _ => (), x := fun _ => 1
      a := fun _ => (0, 1), vi := fun _ => 5, row := fun _ => some 0
      out_cand := by simp [s, l, Rec, linear, lg, first]
      out_eq := by simp [s, linear]
      in_cand := by simp [s, l, Rec, linear, lg, first]
      in_pad := by simp
      in_row := by simp [s, linear]
      nf_inj := fun _ _ _ => Subsingleton.elim _ _
      bal := by simp }, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The supply game can be won: with two digests that share a point, a mint of 5 backs two claims of 5. -/
theorem share_wins {K : Type} [Field K] [Fintype K] (χ : K) :
    let s := linear (K := K) (V := K) (H := Bool) (Dg := Unit) (P := Unit) id Function.injective_id (fun _ _ => True)
      (fun _ _ => True) (by simp) (by simp) (fun _ _ => {(0, 1)}) (fun _ _ => {(1, 1)}) 1 1 1 (by simp) (by simp)
      (by simp)
    let l := [(Sum.inr (Sum.inl ()), χ), (Sum.inl true, 1), (Sum.inl false, 1)]
    s.Share l ∧ ∃ E : Extracted s (fun (c : ℕ) _ => c) l 2 1 1,
      E.iss 0 = 5 ∧ E.ex 0 = 0 ∧ (∀ i, E.ti i = 1 ∧ E.row i = some 0 ∧ E.vi i = 5) ∧
      ∑ k ∈ range 1, E.iss k < ∑ i with 1 ≤ E.ti i, E.vi i + ∑ k ∈ range 1, E.ex k := by
  intro s l
  exact ⟨⟨true, false, 1, 1, (0, 1), (0, 1), by simp [s, l, Rec, linear, lg, first]⟩, {
    ti := fun _ => 1, tO := fun _ => 0, iss := fun _ => 5, ex := fun _ => 0, dg := fun _ => (), z := fun _ => χ
    b := fun _ => (1, 1), Z := fun _ => 1 + χ, c := fun _ => 5, nf := fun i => i = 0, x := fun _ => 1
    a := fun _ => (0, 1), vi := fun _ => 5, row := fun _ => some 0
    out_cand := by simp [s, l, Rec, linear, lg, first]
    out_eq := by simp [s, linear]
    in_cand := by simp [s, l, Rec, linear, lg, first]
    in_pad := by simp
    in_row := by simp [s, linear]
    nf_inj := by decide
    bal := by simp }, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, by simp⟩
end FeedForward
#print axioms FeedForward.linear
#print axioms FeedForward.single_P1
#print axioms FeedForward.batch_P1
#print axioms FeedForward.single_sizes
#print axioms FeedForward.batch_sizes
#print axioms FeedForward.extracted_exists
#print axioms FeedForward.share_wins
