import SeedRecovery.MemoCodec
import Mathlib.Data.List.Induction
/-! Rec as a log: prefixes, the states inside a bundle, where an event comes from. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.SeedWallet.Ver List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {au vr : W} {ch : List (List (Body W))}
theorem run_app {s a b} : X.run o P Hs au vr s (a ++ b) = X.run o P Hs au vr (X.run o P Hs au vr s a) b := foldl_append
theorem run_snoc {s a ρ} : X.run o P Hs au vr s (a ++ [ρ]) = X.run o P Hs au vr s a ++ X.evs o P Hs au vr (X.run o P Hs au vr s a) ρ := run_app
theorem run_pre : ∀ {l s}, s <+: X.run o P Hs au vr s l
  | [], _ => prefix_rfl
  | _ :: l, _ => (prefix_append ..).trans (run_pre (l := l))
theorem run_mono {s a b} (h : a <+: b) : X.run o P Hs au vr s a <+: X.run o P Hs au vr s b := by obtain ⟨t, rfl⟩ := h; rw [run_app]; exact run_pre
theorem rows_mono {a b} (h : a <+: b) : X.rows o a <+: X.rows o b := by
  obtain ⟨t, rfl⟩ := h; simp only [rows, zipIdx_append, flatMap_append]; exact prefix_append ..
/-- a longer chain extends the record -/
theorem Rec_mono {a b} (h : a <+: b) : X.Rec o P Hs au vr a <+: X.Rec o P Hs au vr b := run_mono (rows_mono h)
theorem Rec_le {a b} (h : a ≤ b) : X.Rec o P Hs au vr (ch.take a) ⊆ X.Rec o P Hs au vr (ch.take b) := (Rec_mono (take_prefix_take_left h)).subset
theorem rows_at {t i b} (h : At ch t i b) : ∃ pre, X.rows o (ch.take t) <+: pre ∧ pre ++ X.rowsB o t i b <+: X.rows o (ch.take (t + 1)) := by
  obtain ⟨l, a, e⟩ := h
  have lt := (List.getElem?_eq_some_iff.1 a).1; have li := (List.getElem?_eq_some_iff.1 e).1
  have f : l = l.take i ++ b :: l.drop (i + 1) := by rw [← (List.getElem?_eq_some_iff.1 e).2]; simp
  refine ⟨_, prefix_append _ ((l.take i).zipIdx.flatMap fun y => X.rowsB o t y.2 y.1), ?_⟩
  rw [take_add_one, a]
  conv => rhs; rw [f]
  simp only [rows, Option.toList_some, zipIdx_append, flatMap_append, zipIdx_cons, zipIdx_nil, flatMap_cons, flatMap_nil, length_take, append_nil,
    Nat.min_eq_left (Nat.le_of_lt lt), Nat.min_eq_left (Nat.le_of_lt li), Nat.zero_add, ← append_assoc]
  exact prefix_append ..
variable (o X) in
def Shp (b : Body W) : Prop := (b.pairs.length = X.C * b.As.length ∧ X.fit b.branch b.till = true) ∧ X.shape o b.As.length b.memo = true
theorem Shp.rows {t i b} (s : Shp o X b) : X.rowsB o t i b = (range b.As.length).map (X.row o t i b) := by simp [rowsB, s.1, s.2]
variable (o P Hs X au vr ch) in
/-- S r: the record before cell r of bundle (t, i) -/
structure In (t i : Nat) (b : Body W) (S : Nat → List (SeedWallet.Ev W)) : Prop where
  lo : ∀ r, X.Rec o P Hs au vr (ch.take t) ⊆ S r
  step : ∀ r, S (r + 1) = S r ++ X.evs o P Hs au vr (S r) (X.row o t i b r)
  hi : ∀ r ≤ b.As.length, S r ⊆ X.Rec o P Hs au vr (ch.take (t + 1))
theorem In.mono {t i b S} (h : In o P Hs X au vr ch t i b S) {r r'} (l : r ≤ r') : S r ⊆ S r' := by
  induction l with
  | refl => exact Subset.refl _
  | step _ ih => rw [h.step]; exact ih.trans (subset_append_left ..)
theorem In.ev {t i b S} (h : In o P Hs X au vr ch t i b S) (r) : X.evs o P Hs au vr (S r) (X.row o t i b r) ⊆ S (r + 1) := h.step r ▸ subset_append_right ..
theorem inside {t i b} (h : At ch t i b) (s : Shp o X b) : ∃ S, In o P Hs X au vr ch t i b S := by
  obtain ⟨pre, a, e⟩ := rows_at (o := o) (X := X) h
  refine ⟨fun r => X.run o P Hs au vr [] (pre ++ (range r).map (X.row o t i b)), fun r => (run_mono (a.trans (prefix_append ..))).subset,
    fun r => by rw [range_succ, map_append, ← append_assoc]; exact run_snoc, fun r l => (run_mono (IsPrefix.trans ?_ e)).subset⟩
  rw [s.rows, prefix_append_right_inj]; exact IsPrefix.map _ (by simpa [take_range, Nat.min_eq_left l] using take_prefix r (range b.As.length))
theorem mem_rows {ρ} : ρ ∈ X.rows o ch ↔ ∃ t i b r, At ch t i b ∧ Shp o X b ∧ r < b.As.length ∧ ρ = X.row o t i b r := by
  simp only [rows, mem_flatMap, Prod.exists, mem_zipIdx_iff_getElem?, rowsB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, mem_ite_nil_right, mem_map, mem_range]
  exact ⟨fun ⟨l, t, a, b, i, e, s, r, x, y⟩ => ⟨t, i, b, r, ⟨l, a, e⟩, s, x, y.symm⟩, fun ⟨t, i, b, r, ⟨l, a, e⟩, s, x, y⟩ => ⟨l, t, a, b, i, e, s, r, x, y.symm⟩⟩
/-- induction over the log -/
theorem run_ind {Q : List (Rw W) → List (SeedWallet.Ev W) → Prop} (z : Q [] []) {l} (st : ∀ a ρ s, a ++ [ρ] <+: l → Q a s → Q (a ++ [ρ]) (s ++ X.evs o P Hs au vr s ρ)) :
    Q l (X.run o P Hs au vr [] l) := by
  induction l using reverseRecOn with
  | nil => exact z
  | append_singleton a ρ ih => rw [run_snoc]; exact st a ρ _ prefix_rfl (ih fun a ρ s p => st a ρ s (p.trans (prefix_append ..)))
theorem mem_crs {s : List (SeedWallet.Ev W)} {c} : c ∈ crs s ↔ .cr c ∈ s := by
  simp only [crs, mem_filterMap]; exact ⟨fun ⟨x, m, e⟩ => by cases x <;> cases e; exact m, fun m => ⟨_, m, rfl⟩⟩
theorem mem_outs {s : List (SeedWallet.Ev W)} {c} : c ∈ Ver.outs s ↔ .out c ∈ s := by
  simp only [Ver.outs, mem_filterMap]; exact ⟨fun ⟨x, m, e⟩ => by cases x <;> cases e; exact m, fun m => ⟨_, m, rfl⟩⟩
theorem crs_evs {s ρ} : crs (X.evs o P Hs au vr s ρ) = X.fat o P au vr ρ ++ X.thin o s ρ ++ if X.oOk o vr ρ then X.feeCr o P au vr ρ else [] := by
  simp only [Ver.evs, crs, filterMap_append, filterMap_map, Function.comp_def, filterMap_some]
  split <;> simp [Ver.own, own1, filterMap_flatMap, filterMap_map, Function.comp_def]
theorem sp_evs {s ρ t i n} : SeedWallet.Ev.sp t i n ∈ X.evs o P Hs au vr s ρ ↔ X.oOk o vr ρ = true ∧ ∃ c ∈ spent o P Hs au vr s ρ, ρ.t = t ∧ ρ.i = i ∧ c.nt = n := by
  simp only [Ver.evs]; split <;> simp [*, Ver.own, own1]
end LedgerRules.Safe.SeedWalletLaws
