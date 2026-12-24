import Proofs.ProofBase
/-! Lists under All2. -/
namespace PrimeDesign
variable {α β γ : Type} {R : α → β → Prop}
theorem All2.len : ∀ {l m}, All2 R l m → l.length = m.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.len]
theorem All2.left : ∀ {l m}, All2 R l m → ∀ a ∈ l, ∃ b ∈ m, R a b ∧ (a, b) ∈ l.zip m ∧ (b, a) ∈ m.zip l
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons h1 h2, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h1, by simp, by simp⟩
    · obtain ⟨b, hb, h3, h4, h5⟩ := h2.left a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h3, by simp [h4], by simp [h5]⟩
theorem All2.flip : ∀ {l m}, All2 R l m → All2 (fun b a => R a b) m l
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons h1 h2.flip
theorem All2.right {l m} (h : All2 R l m) : ∀ b ∈ m, ∃ a ∈ l, R a b ∧ (a, b) ∈ l.zip m ∧ (b, a) ∈ m.zip l := fun b hb =>
  let ⟨a, h1, h2, h3, h4⟩ := h.flip.left b hb; ⟨a, h1, h2, h4, h3⟩
theorem All2.zip : ∀ {l m}, All2 R l m → ∀ x ∈ l.zip m, R x.1 x.2
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons h1 h2, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2.zip x hx
theorem All2.imp {S : α → β → Prop} (hi : ∀ a b, R a b → S a b) : ∀ {l m}, All2 R l m → All2 S l m
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (hi _ _ h1) (h2.imp hi)
theorem All2.impm {S : α → β → Prop} : ∀ {l m}, All2 R l m → (∀ a ∈ l, ∀ b ∈ m, R a b → S a b) → All2 S l m
  | _, _, .nil, _ => .nil
  | _, _, .cons h1 h2, hi => .cons (hi _ List.mem_cons_self _ List.mem_cons_self h1)
    (h2.impm fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
theorem All2.and {S : α → β → Prop} : ∀ {l m}, All2 R l m → All2 S l m → All2 (fun a b => R a b ∧ S a b) l m
  | _, _, .nil, .nil => .nil
  | _, _, .cons h1 h2, .cons h3 h4 => .cons ⟨h1, h3⟩ (h2.and h4)
/-- Two lists related to one list. -/
theorem All2.comp {S : γ → β → Prop} : ∀ {l m k}, All2 R l m → All2 S k m → All2 (fun a g => ∃ b, R a b ∧ S g b) l k
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h2, .cons h3 h4 => .cons ⟨_, h1, h3⟩ (h2.comp h4)
theorem All2.map_eq {f : α → γ} {g : β → γ} : ∀ {l m}, All2 (fun a b => f a = g b) l m ↔ l.map f = m.map g
  | [], [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | [], _ :: _ => ⟨nofun, nofun⟩
  | _ :: _, [] => ⟨nofun, nofun⟩
  | a :: l, b :: m => ⟨fun h => by cases h with | cons h1 h2 => simp [h1, All2.map_eq.mp h2],
    fun h => by simp only [List.map_cons, List.cons.injEq] at h; exact .cons h.1 (All2.map_eq.mpr h.2)⟩
theorem All2.eq {l m : List α} (h : All2 (· = ·) l m) : l = m := by simpa using (All2.map_eq (f := id) (g := id)).mp h
theorem All2.of_forall : ∀ {l : List α}, (∀ a ∈ l, ∃ b, R a b) → ∃ m, All2 R l m
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨m, hm⟩ := All2.of_forall (l := l) fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: m, .cons hb hm⟩
theorem All2.pairwise {P : α → α → Prop} {Q : β → β → Prop} (hi : ∀ a a' b b', R a b → R a' b' → P a a' → Q b b') :
    ∀ {l m}, All2 R l m → l.Pairwise P → m.Pairwise Q
  | _, _, .nil, _ => .nil
  | _, _, .cons h1 h2, hp => by
    rw [List.pairwise_cons] at hp ⊢
    exact ⟨fun b hb => let ⟨a, ha, h3, _⟩ := h2.right b hb; hi _ _ _ _ h1 h3 (hp.1 a ha), h2.pairwise hi hp.2⟩
end PrimeDesign
