import Vrf.Transparency.Proof.Bytes.Back.Encode
import Vrf.Transparency.Proof.Bytes.Hide.Jobs
import Vrf.Vole.Proof.CompleteLaw
import Vrf.Transparency.Main.Figures
/-! # Honest proofs are accepted, and the search seldom fails -/
noncomputable section
namespace Vrf.Transparency.Bytes.Back
open Classical Common Vrf.Vole Vrf.Vole.Sound Function
open Vrf.Math hiding val

theorem prove_cases {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {short} (g : (z : Z) → V z)
    (hT : O.T.Correct short) (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {x w} (hw : R.Holds x w) : (val g (O.prove x w)).elim
    (∃ d a a0, O.Stuck short g (val g (O.C.third d a a0))) fun π => val g (O.verify x.1 π) = true ∧
      (∃ σ a δ, val g (O.T.reveal σ a δ π.later.c) = some π.opening) ∧ ∃ (u : _) (l : List R.Ch), l.length = R.more + 1 ∧
      π.later.m1 = x.2.2 u (l.drop R.more) ∧ ∀ r, π.later.msgs r = x.2.2 u (l.drop (R.more - 1 - r)) := by
  rw [Ops.prove_eq]
  simp only [val_bind, val_map]
  cases e : val g (O.search _ _ (List.finRange _)) with
  | none =>
    have := fun i => Ops.stuck_of_none hT e i (List.mem_finRange i)
    simp only [Ops.draft, Chain.talk, val_bind, val_pure] at this
    exact ⟨_, _, _, this⟩
  | some y =>
    refine ⟨Ops.val_verify g hT hS hR hw _ _ e, ?_⟩
    simp only [Ops.draft, Chain.talk, val_bind, val_pure]
    refine ⟨⟨_, _, _, (Ops.val_search g _ e).2.2⟩, _, _, ?_, ?_, fun _ => rfl⟩
    · rw [List.length_map]; exact (Chain.rounds_drop ..).1
    · rw [← List.map_drop, (Chain.rounds_drop ..).2]; rfl
variable {cap cn : ℕ} {g : Full cap} {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L)
theorem form_complete (hl : F.ℓ % 8 = 0) (gr : L.rel.Graded 9) {s w} (tr : L.True s (Lists.inK K (Sum.elim 0 w))) (co) :
    (val g (F.prove co s w)).elim True fun b => val g (F.verify s b) = true := by
  have hT : (F.ops co).T.Correct (Fits G (heap 2, heap 3) 106) :=
    wholeCorrect G T z.Pad (Word 128) (Word 256) 8 4 _ _ _ _ _ _ Form.children fun _ _ _ => (Item.brief_children ..).1
  have := prove_cases g hT exact_G gr (L.complete s _ tr)
  rw [Form.prove, val_map]
  generalize val g ((F.ops co).prove _ _) = r at this
  rcases r with _ | π
  · trivial
  obtain ⟨v, ⟨σ, k, δ, rv⟩, u, l, a, b, c⟩ := this
  have fit : (copath π.later.c).length ≤ 106 := (count_copath _).symm.trans_le ((hT.some g σ k δ _).1 (by rw [rv]; rfl))
  have len : π.opening.length = (tops π.later.c 1).length := by
    simp only [wholeTree, val_ite, val_bind, val_pure] at rv
    split at rv; · cases rv
    refine (congrArg List.length (Option.some.inj rv)).symm.trans ?_
    rw [List.length_append, length_reveal, length_reveal, (tops_perm _).length_eq]; exact count_copath _
  show val g (F.verify s (F.encode π)) = true
  rw [Form.verify, decode_encode' F hl π len fit (fun t => (L.say s (Sum.elim 0 w)).2 u (l.drop (z.steps.length - t))) b
    (fun r => by rw [c, Nat.sub_sub, add_comm]; rfl) fun t i hi => ?_]
  · exact v
  replace a : l.length = z.steps.length + 1 := a
  by_cases ht : t ≤ z.steps.length
  · obtain ⟨x, l', el⟩ := List.exists_cons_of_length_pos (l := l.drop (z.steps.length - t)) (by rw [List.length_drop]; omega)
    have n : l'.length = t := by have := congrArg List.length el; rw [List.length_drop, List.length_cons] at this; omega
    simp only [el]
    exact (L.shaped s _ u (x :: l')).1 i (by erw [Lists.told_length, n]; exact hi)
  · simp only [Lists.say, Nat.sub_eq_zero_of_le (not_le.1 ht).le, List.drop_zero, a, Nat.add_sub_cancel,
      List.getElem?_eq_none le_rfl]; rfl
theorem proveTo_more {x : Item cap} (hn : cn ≤ 2 ^ 32) {co w π} (e : val g (x.F.proveTo cn co x.s w) = some π) :
    val g (x.F.proveTo (2 ^ 32) co x.s w) = some π := by
  have key (σ a h y) (e : val g (x.F.find σ a h (List.range cn)) = some y) : val g (x.F.find σ a h (List.range (2 ^ 32))) = some y := by
    rw [val_find] at e ⊢
    rw [← Nat.add_sub_cancel' hn, List.range_add, List.findSome?_append, e]; rfl
  rw [Form.proveTo, val_bind, val_bind, val_bind, val_map] at e ⊢
  obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 e
  exact (congrArg (Option.map _) (key _ _ _ y a)).trans (congrArg some b)
theorem Kind.bytes {h D} {x : Item cap} {a l} (k : Kind h D x a l) : x.F.ℓ % 8 = 0 := by
  have (long : Bool) : stringBits long % 8 = 0 := by cases long <;> decide
  cases k with
  | key long => have := this long; show (1 * stringBits long + 0 * 320) % 8 = 0; omega
  | labels long n => have := this long; show (1 * stringBits long + n * 320) % 8 = 0; omega
  | shard long => have := this long; show (2 * stringBits long) % 8 = 0; omega
theorem complete (ex : KeysExact) : Complete := by
  intro cap h D t cn g s w π Γ hn r hp m
  by_cases o : Served h cap D s
  swap
  · cases (mem_fixed_val g (noDraw_pure _)).1 ((congrArg (fun p => _ ∈ (fixed g p).support) (if_neg o)).mp m)
  have k := kind s o.1
  rw [prove_str o r] at m
  obtain ⟨c, -, m⟩ := (mem_fixed_bind g).1 m
  have e := proveTo_more hn ((mem_fixed_val g (k.plain.proveTo ..).1).1 m).symm
  have nd : NoDraw ((jobOf h D s).F.prove (read c) (jobOf (cap := cap) h D s).s (str h cap D s w)) := noDraw_prove k.plain _ _
  have := form_complete (g := g) _ (Kind.bytes k) (k.graded ex) (str_honest ex o r).1 (read c)
  rw [← (mem_fixed_val g nd).1 (fixed_prove (g := g) k.plain _ _ ▸ (mem_fixed_val g (k.plain.proveTo ..).1).2 e.symm)] at this
  rw [verify_eq', val_bind, val_ite, if_pos ⟨o.1, (val_all' _).2 hp⟩]
  exact this
theorem frac_and_prod {α β : Type} [Fintype α] [Fintype β] (A : α → Prop) (B : β → Prop) : frac (fun y : α × β => A y.1 ∧ B y.2) = frac A * frac B := by
  rw [frac_prod, frac, Finset.expect_mul]
  refine Finset.expect_congr rfl fun a _ => ?_
  by_cases h : A a <;> simp [h, frac]
theorem frac_nat {α : Type} [Fintype α] (A : α → Prop) : frac A = Nat.card {a // A a} / Nat.card α := by
  rw [frac_eq_card, ← Fintype.card_subtype, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
theorem even_pair {ι : Type} [Fintype ι] {pos : ι → ℕ} {a n : ℕ} (inj : Injective pos) (lt : ∀ k, pos k < a) (hc : a + n ≤ cap) :
    Even fun v : Fin (2 ^ cap) => ((bits pos v : Vole.Bits ι), word n (v.val / 2 ^ a)) := by
  refine (((Even.equiv (.refl _)).prod (even_word n)).comp ((Even.equiv (Equiv.sumArrowEquivProdArrow _ (Fin n) Vole.F2)).comp
    (even_bits (pos := Sum.elim pos (a + ·.val)) (n := cap) ?_ ?_))).congr fun v => Prod.ext (funext fun _ => rfl) ?_
  · rintro (x | x) (y | y) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [inj e]
    · have := lt x; omega
    · have := lt y; omega
    · rw [show x = y from Fin.ext (by omega)]
  · rintro (x | x) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := lt x; omega
    · omega
  · exact (word_numb n a v).symm
theorem share (hc : 137 ≤ cap) (i : ℕ) : 1 / 2 ^ 9 * (7 * 2 ^ 114 / 2 ^ 121) ≤
    frac fun v : Fin (2 ^ cap) => (Form.pass i (v.val % 2 ^ 137)).filter (Form.seeds ·.2 ≤ 106) ≠ none := by
  have ev := even_pair (a := 128) (n := 9) spotNo_inj (fun k => (spotNo_lt k).trans (by omega)) hc
  have lo := Nat.le_of_lt_succ (Openings.values.1.trans_le (Openings.fits_of (name := Bytes.nameOf)
    (fun s a t b e => by have := node_name a; rw [e, node_name b] at this; omega) (fun t _ => by rw [Bytes.nameOf, Fin.val_ofNat]) rfl 106))
  rw [← heap_eq, ← heap_eq] at lo
  refine le_trans ?_ ((ev fun y => (y.1 ≠ 0 ∧ Form.seeds y.1 ≤ 106) ∧ y.2 = 0).symm.le.trans (frac_mono fun v ⟨a, b⟩ => ?_))
  · refine le_of_le_of_eq ?_ (@frac_and_prod _ _ (_) (_) (fun c : G.Chal => c ≠ 0 ∧ Form.seeds c ≤ 106) fun y : Word 9 => y = 0).symm
    rw [frac_point, @frac_nat _ (_), Openings.card_chal, Fintype.card_fin, mul_comm]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; gcongr; exact_mod_cast lo
  · rw [Form.pass, bits_mod fun k => (spotNo_lt k).trans (by omega), field_mod (a := 128) (n := 9) (m := 137) le_rfl,
      if_pos ⟨(Fin.val_ofNat ..).symm.trans (congrArg Fin.val b), a.1⟩, Option.filter_some,
      if_pos (decide_eq_true a.2)]
    nofun
theorem givesUp : GivesUp := by
  intro cap c hc h1 h2
  let E (i : ℕ) (v : Fin (2 ^ cap)) := (Form.pass i (v.val % 2 ^ 137)).filter (Form.seeds ·.2 ≤ 106) = none
  refine le_trans ?_ (all_fail (p := 1 / 2 ^ 9 * (7 * 2 ^ 114 / 2 ^ 121)) (k := 160) h1 (by norm_num) (by norm_num)).2
  refine (chance_frac fun p : Fin (2 ^ 32) → Fin (2 ^ cap) => ((lookup (cap := cap) false 0 true).faker c).found p = none).trans_le
    ((frac_mono fun p a (i : Fin c) => ?_).trans ((Even.pick (e := Fin.castLE h2) (Fin.castLE_injective h2) fun y => ∀ i : Fin c, E i (y i)).trans_le ?_))
  · have := List.findSome?_eq_none_iff.1 a i (List.mem_range.2 i.2)
    rwa [show Fin.ofNat _ i.val = Fin.castLE h2 i from Fin.ext (Nat.mod_eq_of_lt (i.2.trans_le h2))] at this
  rw [frac_pi fun (i : Fin c) v => E i v]
  refine (Finset.prod_le_prod₀ (fun _ _ => frac_nonneg _) fun (i : Fin c) _ => le_sub_comm.1 ((share hc i).trans_eq (frac_not (E i)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end Vrf.Transparency.Bytes.Back
