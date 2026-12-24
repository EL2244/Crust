import EKEX.Run.Assembly
import EKEX.Run.Shown

/-! # Every commitment has an opening

Alice's planted vector survives Bob's moves and her own: it keeps its signs, and its value follows the scripts. -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
variable {S : Schedule} {r : ℕ} {p : ℕ} [Modulus p] {V : ℕ}

/-- The value of the commitment of round `r`, if Alice does not relay twice running. -/
def valueIn (σ : S.Scripts p) (r : ℕ) : Fin S.marked → ZMod p :=
  if σ.1.relays r then σ.2.turn (r - 1) *ᵥ σ.1.value (r - 1) + σ.2.shift (r - 1) + σ.1.value r else σ.1.value r

theorem mask_opening {n : ℕ} {K : Type} (g : Mask n) (v : K → ZMod p) (w) :
    g.apply (opening v w) = opening v fun i => g.2 i ^^ w (g.1 i) := by
  ext (_ | _) <;> simp [Mask.apply, opening, sign_xor]

theorem assemble_opens {D : ℕ → ℕ} (σ : Fin V → S.Scripts p) (i : Fin V) (r : ℕ)
    (alternates : (σ i).1.relays r → ¬(σ i).1.relays (r - 1)) :
    ∀ s ∈ (S.assemble D r fun i => .inl (σ i)).support, ∃ w, (s i).2.2 = opening (valueIn (σ i) r) w := by
  have part {r D} {prepare : Fin V → Law (S.Draft r p)} {s}
      (h : s ∈ (together (S.prescribes r) D prepare fun i => S.complete r (σ i).1).support) :
      ∃ x ∈ (prepare i).support, ∃ β, s i ∈ (S.complete r (σ i).1 x β).support := by
    obtain ⟨x, hx, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨body, -, h⟩ := Law.mem_support_bind.1 h
    exact ⟨_, Law.mem_support_pi.1 hx i, _, Law.mem_support_pi.1 h i⟩
  have fresh {r past β} {s : S.Stage r p} (own : ¬(σ i).1.relays r) (h : s ∈ (S.complete r (σ i).1 (past, none) β).support) :
      ∃ w, s.2.2 = opening (valueIn (σ i) r) w := by
    obtain ⟨_, -, h⟩ := Law.mem_support_bind.1 h
    rw [newOpening, ite_eq_right own, law_map] at h
    obtain ⟨w, rfl⟩ := mem_support_law.1 h
    exact ⟨w, by rw [valueIn, ite_eq_right own]⟩
  induction r with
  | zero =>
    intro s hs
    obtain ⟨x, hx, β, h⟩ := part hs
    obtain rfl : x = ((), none) := Finset.mem_singleton.1 (Law.support_pure _ ▸ hx)
    exact fresh (fun h => alternates h h) h
  | succ r ih =>
    intro s hs
    obtain ⟨before, old, hs⟩ := Law.mem_support_bind.1 hs
    obtain ⟨x, hx, β, h⟩ := part hs
    obtain ⟨a, ha, hx⟩ := Law.mem_support_bind.1 hx
    split_ifs at hx with relays
    swap
    · obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ hx)
      exact fresh relays h
    have own : ¬(σ i).1.relays r := alternates relays
    obtain ⟨w, planted⟩ := ih (absurd · own) before old
    obtain ⟨b, -, ha⟩ := Law.mem_support_bind.1 ha
    obtain ⟨g, -, rfl⟩ := Law.mem_support_map.1 ha
    obtain ⟨o, ho, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨g', rfl⟩ := mem_support_law.1 ho
    obtain ⟨γ, -, rfl⟩ := Law.mem_support_map.1 hx
    have add (v c : Fin S.marked → ZMod p) (w : Fin (S.n (r + 1)) → Bool) : opening v w + Sum.elim c 0 = opening (v + c) w :=
      funext (Sum.rec (fun _ => rfl) fun _ => add_zero _)
    simp only [complete, Law.support_pure, Finset.mem_singleton] at h
    simp only [h, planted, carried_opening, mask_opening, add, valueIn, ite_eq_left relays, ite_eq_right own]
    exact ⟨_, rfl⟩

end EKEX.Schedule
