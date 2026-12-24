import Vrf.Nizk.Statement.Digests
import Vrf.Nizk.Proof.Rom
import Vrf.Nizk.Proof.Along
import Vrf.Math.TableClash
/-! # Two-step hashes: the translating host, and the chance that digests clash -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P α : Type} {RG : G → Type} {V : Z → Type}

/-- Calls of a game: other calls, honest calls to the first family, the adversary's calls to the second, and extraction. -/
inductive Mix (G Z Y S P : Type) | other (g : G) | left (z : Z) | right (y : Y) | read (s : S) (π : P)
abbrev Mix.Reply {Y : Type} (RG : G → Type) (V : Z → Type) (U : Y → Type) (W : Type) : Mix G Z Y S P → Type
  | .other g => RG g | .left z => V z | .right y => U y | .read .. => Option W
def find (Φ : α → Prop) : Option α := if h : ∃ a, Φ a then some h.choose else none
theorem find_cases (Φ : α → Prop) : (find Φ = none ∧ ∀ a, ¬ Φ a) ∨ ∃ a, find Φ = some a ∧ Φ a := by
  unfold find; split
  · rename_i h; exact .inr ⟨_, rfl, h.choose_spec⟩
  · rename_i h; exact .inl ⟨rfl, fun a x => h ⟨a, x⟩⟩
theorem cast_mul_le {a b : ℕ} (h : a ≤ b) (c : ℝ≥0∞) : (a : ℝ≥0∞) * c ≤ b * c := by gcongr
namespace Digests
variable (δ : Digests V)
abbrev Out := Σ b, Fin (δ.k b) → δ.D
abbrev OutV : δ.Out → Type := fun o => δ.O o.1
abbrev Game (RG : G → Type) (S P W : Type) := Prog (Mix G Z δ.Pt S P) (Mix.Reply RG V δ.Ans W)
/-- Parts hashed by the adversary, parts of honest calls, the log, and the outer queries that matched no point. -/
structure Desk where (K T : List δ.A) (L : Log V) (U : List δ.Out)
def partsOf (z : Z) : List δ.A := match δ.ι.split z with
  | .inl τ => List.ofFn (δ.parts τ.1.1 τ.1.2) | .inr _ => []
variable {δ}
def Fits (H : δ.A → δ.D) (D : δ.A → Prop) (o : δ.Out) (p : δ.F o.1) : Prop :=
  ∀ j, D (δ.parts o.1 p j) ∧ H (δ.parts o.1 p j) = o.2 j
variable (ok : δ.Mark → Prop)
def Clash (H : δ.A → δ.D) (D : δ.A → Prop) (U : List δ.Out) : Prop :=
  (∃ a a', D a ∧ D a' ∧ a ≠ a' ∧ H a = H a') ∨ ∃ o ∈ U, ∃ p, ok ⟨o.1, p⟩ ∧ Fits H D o p
def Bad (H : δ.A → δ.D) (s : δ.Desk) : Prop := Clash ok H (fun a => a ∈ s.K ∨ a ∈ s.T) s.U
/-- The host of the first family, for a fixed inner hash. -/
def translate (ex : Log V → S → P → Option W) (H : δ.A → δ.D) : (c : Mix G Z δ.Pt S P) → δ.Desk →
    World (Two RG δ.OutV) V (c.Reply RG V δ.Ans W × δ.Desk)
  | .other g, s => (·, s) <$> call (Sum.inl (Sum.inl g))
  | .left z, s => (fun v => (v, { s with T := δ.partsOf z ++ s.T, L := ⟨z, v⟩ :: s.L })) <$> call (Sum.inr z)
  | .right (.inner a), s => pure (H a, { s with K := a :: s.K })
  | .right (.rest y), s => (fun v => (v, { s with L := ⟨y.1, v⟩ :: s.L })) <$> call (Sum.inr y.1)
  | .right (.outer b d), s => (find fun p => ok ⟨b, p⟩ ∧ Fits H (· ∈ s.K) ⟨b, d⟩ p).elim
      ((·, { s with U := ⟨b, d⟩ :: s.U }) <$> call (R := Two (Two RG δ.OutV) V) (Sum.inl (Sum.inr (⟨b, d⟩ : δ.Out)))) fun p =>
      (fun v => (δ.ι.m ⟨b, p⟩ v, { s with L := ⟨δ.ι.e ⟨b, p⟩, v⟩ :: s.L })) <$> call (Sum.inr (δ.ι.e ⟨b, p⟩))
  | .read x π, s => pure (ex s.L x π, s)

variable {ok}
theorem Fits.congr {H H' : δ.A → δ.D} {D D' : δ.A → Prop} {o p} (h : Fits H D o p) (d : ∀ a, D a → D' a ∧ H' a = H a) :
    Fits H' D' o p := fun j => ⟨(d _ (h j).1).1, (d _ (h j).1).2.trans (h j).2⟩
theorem Clash.congr {H H' : δ.A → δ.D} {D D' : δ.A → Prop} {U U'} (h : Clash ok H D U) (d : ∀ a, D a → D' a ∧ H' a = H a)
    (u : U ⊆ U') : Clash ok H' D' U' := by
  rcases h with ⟨a, a', x, y, n, e⟩ | ⟨o, i, p, x, y⟩
  · exact .inl ⟨a, a', (d _ x).1, (d _ y).1, n, by rw [(d _ x).2, (d _ y).2, e]⟩
  · exact .inr ⟨o, u i, p, x, y.congr d⟩

variable [Fintype δ.A] (pos : δ.A → ℕ) (hpos : ∀ b p j, pos (δ.parts b p j) = j.val)
theorem mean_new {D : Finset δ.A} {a} (ha : a ∉ D) (g : δ.A → δ.D) (Φ : (δ.A → δ.D) → ℝ≥0∞) :
    mean (unif (δ.A → δ.D)) (fun H => Φ (D.piecewise g H)) =
    mean (unif δ.D) fun v => mean (unif (δ.A → δ.D)) fun H => Φ ((insert a D).piecewise (update g a v) H) := by
  rw [TableClash.unif_update a]
  congr! 5 with v H
  funext u
  by_cases hu : u = a
  · subst hu; simp [ha]
  · by_cases hD : u ∈ D <;> simp [hu, hD]
include hpos
theorem clash_new {D : Finset δ.A} {a} (ha : a ∉ D) (g : δ.A → δ.D) (U : List δ.Out) :
    mean (unif δ.D) (fun v => ind (Clash ok (update g a v) (· ∈ insert a D) U)) ≤
      ind (Clash ok g (· ∈ D) U) + (D.card + U.length : ℕ) * (Fintype.card δ.D : ℝ≥0∞)⁻¹ := by
  let at' (o : δ.Out) : δ.D := if h : pos a < δ.k o.1 then o.2 ⟨_, h⟩ else Classical.arbitrary _
  let X : Finset δ.D := D.image g ∪ (U.map at').toFinset
  have hX : X.card ≤ D.card + U.length := (Finset.card_union_le ..).trans
    (add_le_add Finset.card_image_le ((List.toFinset_card_le _).trans (by simp)))
  have old : ∀ v u, u ∈ D → update g a v u = g u := fun v u hu => update_of_ne (fun e : u = a => ha (e ▸ hu)) _ _
  refine (mean_mono _ fun v _ => (ind_mono (p' := Clash ok g (· ∈ D) U ∨ ∃ x ∈ X, v = x) fun c => ?_).trans
    (ind_or_le _ _)).trans ?_
  · rcases c with ⟨x, y, hx, hy, n, e⟩ | ⟨o, i, p, x, y⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact (n rfl).elim
      · exact .inr ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem g hy'), by rwa [update_self, old _ _ hy'] at e⟩
      · exact .inr ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem g hx'), by rw [update_self, old _ _ hx'] at e; exact e.symm⟩
      · exact .inl (.inl ⟨x, y, hx', hy', n, by rwa [old _ _ hx', old _ _ hy'] at e⟩)
    · by_cases h : ∃ j, δ.parts o.1 p j = a
      · obtain ⟨j, hj⟩ := h
        have e : pos a = j.val := hj ▸ hpos _ _ _
        refine .inr ⟨at' o, Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem i)), ?_⟩
        have := (y j).2
        rw [hj, update_self] at this
        simp only [at', dif_pos (e ▸ j.2 : pos a < _), this]
        exact congrArg _ (Fin.ext e.symm)
      · refine .inl (.inr ⟨o, i, p, x, fun j => ?_⟩)
        have m := (Finset.mem_insert.1 (y j).1).resolve_left fun e => h ⟨j, e⟩
        exact ⟨m, (old v _ m).symm.trans (y j).2⟩
  · rw [mean_add, mean_const]
    refine add_le_add_right ((mean_ind_exists_le _ _ _).trans ?_) _
    simp only [TableClash.unif_eq, Finset.sum_const, nsmul_eq_mul]
    gcongr
theorem clash_end (l : List δ.A) (D : Finset δ.A) (g : δ.A → δ.D) (U : List δ.Out) :
    mean (unif (δ.A → δ.D)) (fun H => ind (Clash ok (D.piecewise g H) (fun a => a ∈ D ∨ a ∈ l) U)) ≤
      ind (Clash ok g (· ∈ D) U) + (l.length * (D.card + l.length + U.length) : ℕ) * (Fintype.card δ.D : ℝ≥0∞)⁻¹ := by
  induction l generalizing D g with
  | nil => exact le_add_right (mean_le _ fun H _ => ind_mono fun c => c.congr (fun a h => by
      have : a ∈ D := by simpa using h
      simp [this]) fun _ h => h)
  | cons a l ih =>
    by_cases ha : a ∈ D
    · refine le_trans (mean_mono _ fun H _ => ind_mono fun c => c.congr (fun x h => ⟨?_, rfl⟩) fun _ h => h) ((ih D g).trans ?_)
      · rcases h with h | h
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          exacts [.inl ha, .inr h]
      · gcongr <;> simp
    · rw [mean_new ha g fun H => ind (Clash ok H _ U)]
      refine (mean_mono _ fun v _ => le_trans (mean_mono _ fun H _ => ind_mono fun c => c.congr
        (fun x h => ⟨by simpa [or_assoc, or_left_comm] using h, rfl⟩) fun _ h => h) (ih (insert a D) (update g a v))).trans ?_
      rw [mean_add_const, Finset.card_insert_of_notMem ha]
      refine (add_le_add_left (clash_new pos hpos ha g U) _).trans ?_
      rw [add_assoc, ← add_mul, ← Nat.cast_add, List.length_cons]
      gcongr; nlinarith
end Digests
end Vrf.Nizk
