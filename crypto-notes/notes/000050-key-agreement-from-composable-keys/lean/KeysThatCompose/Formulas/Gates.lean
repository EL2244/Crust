import KeysThatCompose.Formulas.LiteralRules

/-!
# Making the shares of a new line from those of the old one

Each literal of the new line gets its share from a gate, which applies a rule to one or two literals of the old line.
This file says when a choice of gates turns sharings into sharings, and provides the wirings from which the rules about
formulas are made: copying a part of the old line, adding two equal parts, and distributing.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations Formula

variable {G X : Type}

/-- The use of a rule whose premise has one or two literals. These stand at the positions `left` and `right` of the old
line. A gate that serves to distribute multiplies its result by the share at `scale`. -/
structure Gate (G : Type) where
  premise : Formula G
  conclusion : Formula G
  left : Position
  right : Position
  scale : Option Position

def Gate.value (g : Gate G) (c : Position → F2) : F2 := (g.premise.either * c g.left + c g.right) * g.scale.elim 1 c

/-- The gate, if any, that serves each literal of a formula. -/
abbrev Wiring (G : Type) : Type := Position → Option (Gate G)

/-- One wiring for each half of a formula. -/
def Wiring.both (left right : Wiring G) : Wiring G :=
  fun o => o.head?.bind fun b => bif b then right o.tail else left o.tail

/-- Go down to the first stop `π`, and use the wiring `w π` from there. -/
def Wiring.descend (stop : Position → Prop) (w : Position → Wiring G) : Wiring G :=
  fun o => w (firstStop stop o) (o.drop (firstStop stop o).length)

theorem Reaches.descend {stop : Position → Prop} {π : Position} (h : Reaches stop π) (here : stop π)
    (w : Position → Wiring G) : (fun o => Wiring.descend stop w (π ++ o)) = w π := by
  simp only [Wiring.descend, h.firstStop_append here, List.drop_left]

/-! ## Wirings that work -/

/-- When the old line has the shares `c`, the wiring gives the formula a sharing of `s`, and uses only valid gates. -/
inductive Wired (valid : Gate G → Prop) (c : Position → F2) : Formula G → Wiring G → (s : F2) → Prop
  | idle {B} : Wired valid c B (fun _ => none) 0
  | trivial {i z s} : Wired valid c (lit (i, z, z)) (fun _ => none) s
  | gate {w} (g : Gate G) : valid g → g.conclusion.IsClause → (∀ o ∈ g.conclusion.leaves, w o = some g) →
      Wired valid c g.conclusion w (g.value c)
  | and {B₀ B₁ w s} : Wired valid c B₀ (fun o => w (false :: o)) s → Wired valid c B₁ (fun o => w (true :: o)) s →
      Wired valid c (B₀ ⋏ B₁) w s
  | or {B₀ B₁ w s₀ s₁ s} : Wired valid c B₀ (fun o => w (false :: o)) s₀ →
      Wired valid c B₁ (fun o => w (true :: o)) s₁ → s₀ + s₁ = s → Wired valid c (B₀ ⋎ B₁) w s

variable {valid : Gate G → Prop} {c : Position → F2} {A B : Formula G} {w : Wiring G} {s s' : F2}

theorem Wired.of_eq (h : Wired valid c B w s) (eq : s = s') : Wired valid c B w s' := eq ▸ h

variable [Group G]

theorem wired_of_cases (v : Position → F2) (h : ∀ π ∈ B.cases, Wired valid c (B.part π) (fun o => w (π ++ o)) (v π)) :
    Wired valid c B w (B.cases.map v).sum := by
  induction B generalizing w v with
  | or B₀ B₁ left right =>
    rw [cases, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map] at h
    exact .or (left _ h.1) (right _ h.2) (by simp [cases, Function.comp_def])
  | _ => simpa [cases] using h

/-- The gate that serves a literal is valid, and has that literal among its conclusions. -/
theorem Wired.serves (h : Wired valid c B w s) {o : Position} {g : Gate G} (leaf : o ∈ B.leaves) (eq : w o = some g) :
    valid g ∧ (B.part o).label ∈ g.conclusion.literals := by
  induction h generalizing o with
  | idle | trivial => cases eq
  | gate g' isValid _ same =>
    obtain rfl : g' = g := Option.some.inj ((same o leaf).symm.trans eq)
    exact ⟨isValid, List.mem_map_of_mem leaf⟩
  | and _ _ left right | or _ _ _ left right =>
    simp only [leaves, List.mem_append, List.mem_map] at leaf
    rcases leaf with ⟨o, mem, rfl⟩ | ⟨o, mem, rfl⟩
    exacts [left mem eq, right mem eq]

theorem Formula.IsClause.canShare {allowed : Position → Literal G → F2 → Prop} (h : B.IsClause) (t : Literal G → F2)
    (ok : ∀ o ∈ B.leaves, ∀ P, allowed o P (t P)) : B.CanShare allowed (B.literals.map t).sum := by
  induction B generalizing allowed with
  | lit P => simpa [CanShare] using ok [] (by simp [leaves]) P
  | and => exact h.elim
  | or B₀ B₁ left right =>
    exact ⟨_, _, by simp, left h.1 fun o _ => ok _ (by simpa [leaves]), right h.2 fun o _ => ok _ (by simpa [leaves])⟩

/-- However each gate divides its value among its conclusions, the literals get a sharing of `s`. -/
theorem Wired.canShare (h : Wired valid c B w s) (t : Gate G → Literal G → F2)
    (divides : ∀ o ∈ B.leaves, ∀ g, w o = some g → (g.conclusion.literals.map (t g)).sum = g.value c) :
    B.CanShare (fun o P b => (w o).elim (P.2.1 = P.2.2 ∨ b = 0) fun g => b = t g P) s := by
  induction h with
  | @idle B =>
    clear divides
    induction B with
    | lit => exact .inr rfl
    | and _ _ left right => exact ⟨left, right⟩
    | or _ _ left right => exact ⟨0, 0, rfl, left, right⟩
  | trivial => exact .inl rfl
  | gate g _ clause same =>
    obtain ⟨o, leaf⟩ := g.conclusion.exists_leaf
    rw [← divides o leaf g (same o leaf)]
    exact clause.canShare _ fun o leaf P => by rw [same o leaf, Option.elim_some]
  | and _ _ left right =>
    exact ⟨left fun o _ => divides _ (by simpa [leaves]), right fun o _ => divides _ (by simpa [leaves])⟩
  | or _ _ sum left right =>
    exact ⟨_, _, sum, left fun o _ => divides _ (by simpa [leaves]), right fun o _ => divides _ (by simpa [leaves])⟩

/-! ## Copying, adding and distributing parts of the old line -/

/-- Copy the part of `A` at `σ`, literal by literal. -/
def Wiring.copy (A : Formula G) (σ : Position) (scale : Option Position) : Wiring G :=
  fun o => some ⟨A.part (σ ++ o), A.part (σ ++ o), σ ++ o, σ ++ o, scale⟩

/-- Add the equal parts of `A` at `σ` and `σ'`, literal by literal. -/
def Wiring.add (A : Formula G) (σ σ' : Position) : Wiring G :=
  fun o => some ⟨A.part (σ ++ o) ⋎ A.part (σ ++ o), A.part (σ ++ o), σ ++ o, σ' ++ o, none⟩

/-- The disjunct of `A` that has the same number as the disjunct of `B` at `ρ`. -/
def partner (A B : Formula G) (ρ : Position) : Position := A.cases.getD (B.cases.idxOf ρ) []

/-- Distribute the conjunction at `π` so as to make `B`. Each case takes the common conjunct times the share of its own
disjunct, and its own disjunct times the common share. -/
def Wiring.distribute (A : Formula G) (π : Position) (B : Formula G) : Wiring G :=
  descend (fun ρ => (B.part ρ).either = 0) fun ρ =>
    both (copy A (π ++ [false]) (some (π ++ [true] ++ partner (A.part (π ++ [true])) B ρ)))
      (copy A (π ++ [true] ++ partner (A.part (π ++ [true])) B ρ) (some π))

variable [DecidableEq G] [Finite G] [MulAction G X] (known : Finset (Literal G)) (H : ℕ → Subgroup G) (x : X) (r : ℕ)
  (held : Position → Derivations.Literal (Keys known G))

/-- The gate takes at most `r` rounds and fits the old line `A`, whose literals Bob has turned into `held`. -/
structure Gate.Valid (A : Formula G) (g : Gate G) : Prop where
  gadget : (chooseGadget known H x g.premise g.conclusion).Valid H x r (held g.left) (held g.right)
    g.conclusion.literals
  agree : g.premise.either = 0 → ∀ c, A.Shares c → c g.left = c g.right
  idle : r = 0 → ∀ c, g.value c = c g.right

variable {known H x r held} {π σ σ' : Position}

variable (H held) in
/-- Bob has left the part of `A` at `σ` as it is. -/
def Untouched (A : Formula G) (σ : Position) : Prop := ∀ o, held (σ ++ o) = meaning H (A.part (σ ++ o)).label

omit [DecidableEq G] in
theorem Untouched.below (h : Untouched H held A σ) (ρ : Position) : Untouched H held A (σ ++ ρ) :=
  fun o => List.append_assoc .. ▸ h (ρ ++ o)

omit [DecidableEq G] in
theorem Untouched.eq (h : Untouched H held A σ) : held σ = meaning H (A.part σ).label := List.append_nil σ ▸ h []

theorem wired_copy {scale : Option Position} (shares : A.Shares c) (same : Untouched H held A σ) (eq : A.part σ = B)
    (idle : r = 0 → scale = none) :
    Wired (Gate.Valid known H x r held A) c B (.copy A σ scale) (c σ * scale.elim 1 c) := by
  have below (σ b) : (fun o => Wiring.copy A σ scale (b :: o)) = Wiring.copy A (σ ++ [b]) scale := by
    funext o
    simp only [Wiring.copy, List.append_assoc, List.singleton_append]
  induction B generalizing σ with
  | lit P =>
    refine (Wired.gate ⟨lit P, lit P, σ, σ, scale⟩ ⟨?_, fun _ _ _ => rfl, fun zero => by simp [Gate.value, idle zero]⟩
      True.intro (by simp [leaves, Wiring.copy, eq])).of_eq (by simp [Gate.value])
    simpa [chooseGadget, same.eq, eq] using Gadget.valid_keep
  | and B₀ B₁ left right =>
    refine .and ?_ ?_ <;> rw [below]
    exacts [(shares.and eq).1 ▸ left (same.below _) (by simp [eq]),
      (shares.and eq).2 ▸ right (same.below _) (by simp [eq])]
  | or B₀ B₁ left right =>
    exact .or (below σ _ ▸ left (same.below [false]) (by simp [eq]))
      (below σ _ ▸ right (same.below [true]) (by simp [eq])) (by rw [← add_mul, shares.or eq])

theorem wired_add (pos : 0 < r) (shares : A.Shares c) (same : Untouched H held A σ) (same' : Untouched H held A σ')
    (eq : A.part σ = B) (eq' : A.part σ' = B) :
    Wired (Gate.Valid known H x r held A) c B (.add A σ σ') (c σ + c σ') := by
  have below (σ σ' b) : (fun o => Wiring.add A σ σ' (b :: o)) = Wiring.add A (σ ++ [b]) (σ' ++ [b]) := by
    funext o
    simp only [Wiring.add, List.append_assoc, List.singleton_append]
  induction B generalizing σ σ' with
  | lit P =>
    refine (Wired.gate ⟨lit P ⋎ lit P, lit P, σ, σ', none⟩ ⟨?_, by simp, (absurd · pos.ne')⟩ True.intro
      (by simp [leaves, Wiring.add, eq])).of_eq (by simp [Gate.value])
    simp only [chooseGadget, same.eq, same'.eq, eq, eq', not_isLiteral_or, label, either, ↓reduceIte]
    exact (Gadget.valid_direct (C := P)
      (Inference.valid_contract (P := onBlocks H P) (isMask_uniformIn _)).lift.everywhere).mono pos
  | and B₀ B₁ left right =>
    refine .and ?_ ?_ <;> rw [below]
    · exact (left (same.below _) (same'.below _) (by simp [eq]) (by simp [eq'])).of_eq
        (by rw [(shares.and eq).1, (shares.and eq').1])
    · exact (right (same.below _) (same'.below _) (by simp [eq]) (by simp [eq'])).of_eq
        (by rw [(shares.and eq).2, (shares.and eq').2])
  | or B₀ B₁ left right =>
    exact .or (below σ σ' _ ▸ left (same.below [false]) (same'.below [false]) (by simp [eq]) (by simp [eq']))
      (below σ σ' _ ▸ right (same.below [true]) (same'.below [true]) (by simp [eq]) (by simp [eq']))
      (by rw [add_add_add_comm, shares.or eq, shares.or eq'])

theorem wired_distribute {A₀ A₁ : Formula G} (pos : 0 < r) (shares : A.Shares c) (same : Untouched H held A π)
    (eq : A.part π = A₀ ⋏ A₁) (disjuncts : B.disjuncts = A₁.disjuncts.map (A₀ ⋏ ·)) :
    Wired (Gate.Valid known H x r held A) c B (.distribute A π B) (c π) := by
  have second : A.part (π ++ [true]) = A₁ := by simp [eq]
  rw [disjuncts_eq, disjuncts_eq] at disjuncts
  have partners : B.cases.map (partner A₁ B) = A₁.cases :=
    List.ext_getElem (by simpa using congrArg List.length disjuncts) fun k _ hk => by
      simp [partner, B.nodup_cases.idxOf_getElem, hk]
  rw [← partners, List.map_map, List.map_map, List.map_inj_left] at disjuncts
  refine (wired_of_cases (fun ρ => c π * c (π ++ [true] ++ partner A₁ B ρ)) fun ρ mem => ?_).of_eq ?_
  · rw [Wiring.distribute, (reaches_of_mem_cases mem).1.descend (reaches_of_mem_cases mem).2, disjuncts ρ mem, second]
    refine .and ?_ ?_
    · exact (wired_copy (B := A₀) shares (same.below _) (by simp [eq]) (absurd · pos.ne')).of_eq
        (congrArg (· * _) (shares.and eq).1)
    · exact (wired_copy shares ((same.below _).below _) (by rw [part_append, second]) (absurd · pos.ne')).of_eq
        (mul_comm ..)
  · have total := shares.sum_cases second
    rw [← partners, List.map_map, (shares.and eq).2] at total
    exact (List.sum_map_mul_left ..).trans ((congrArg _ total).trans (F2.mul_self _))

end KeysThatCompose.Logic
