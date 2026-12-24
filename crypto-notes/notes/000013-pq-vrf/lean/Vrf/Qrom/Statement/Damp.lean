import Quantum.Phases.Statement
/-! # Damping

Two games differ only in how they answer oracle calls, and both answers may follow the game's state. A finder that holds
both hosts runs the attacker once. In each layer a fresh qubit chooses the host, and the finder measures whether the qubit
has changed. It tests points only classically, by asking both hosts. The gap between the games is at most (2 + ln d) √P, for
the chance P of a find.

The log-odds of the qubit is drawn from the midpoints of J equal cells of [-ln d, ln d], for any
J ≥ ln d. Classical calls do not count in d: the finder asks both
hosts and compares. The depth d, the counts and the XOR premise cover all oracles that o marks, also those on which the
hosts agree. Limits: gates are not counted, the draw and the qubit's turn are exact, both hosts read their state in
superposition at no price, and private oracles need a PRF or an independent family. -/
noncomputable section
namespace Vrf.Qrom.Damp
open Classical Common Quantum Quantum.Puncture Quantum.Phases Quantum.Textbook
variable {I Q G α σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-! ## The finder -/
/-- The reflection that exchanges |0> and √(1 - p) |0> + √p |1>, on a qubit that is held in equal copies. -/
def turn (p : ℝ) : Matrix (Bits S) (Bits S) ℂ := fun c c' =>
  if c = allBits false then (if c' = allBits false then √(1 - p) else if c' = allBits true then √p else 0 : ℝ)
  else if c = allBits true then (if c' = allBits false then √p else if c' = allBits true then -√(1 - p) else 0 : ℝ)
  else if c = c' then 1 else 0
/-- The points that the slots of a layer query in the basis state z. -/
def points (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (z : (twin S).Basis) : List Q :=
  l.toList.filterMap fun u => match f (z.1 u).1 with | .ask x _ => some x | _ => none
variable (h : Bool → (x : Q) → σ → Prog G RG (R x × σ))
/-- Asks both hosts classically at each listed point, and returns the first at which their answers differ. -/
def pick (s : σ) : List Q → Prog G RG (Option Q)
  | [] => pure none
  | x :: l => do if (← h false x s).1 = (← h true x s).1 then pick s l else pure (some x)
/-- The run at the weight p. It outputs whether it found in a layer, the point and the host's state. -/
def damp (o : Q → Bool) (p : ℝ) : Tree S Q R α → σ → Tree (twin S) G RG (Option (Bool × Q × σ))
  | .ret _, _ => .ret none
  | .draw ω k, s => .draw ω fun b => damp o p (k b) s
  | .ask x k, s => after (h false x s) fun r => if o x then
      after (h true x s) fun r' => if r.1 = r'.1 then damp o p (k r.1) r.2 else .ret (some (false, x, s))
      else damp o p (k r.1) r.2
  | .act m op k, s => .act m (fun i => Unrolled.widen apart (op i)) fun i => damp o p (k i) s
  | .layer l f k, s => .act 0 (fun _ => onBits (turn p)) fun _ =>
      .layer l (fun xb => Prod.fst <$> (f xb.1).serve (h xb.2) s) <| .act 0 (fun _ => onBits (turn p)) fun _ =>
      .act 1 (Weak.trial 0 fun z => (apart z).2 ≠ allBits false) fun
        | 0 => damp o p k s
        | 1 => .act _ (measure (twin S)) fun n =>
            after (pick h s ((Finset.univ.filter fun z => (Fintype.equivFin _ z).castSucc = n).toList.flatMap (points l f)))
              fun r => .ret (r.map (true, ·, s))
/-- The log-odds: an end of [-ln d, ln d], or the midpoint of one of J equal cells. -/
def odds (d J : ℕ) : Bool ⊕ Fin J → ℝ
  | .inl b => if b then Real.log d else -Real.log d
  | .inr j => ((2 * j + 1) / J - 1) * Real.log d
/-- Each end has the chance 1/(2 + ln d), and the cells share the rest equally (for J ≥ ln d, which Grid states). -/
def grid (d J : ℕ) : PMF (Bool ⊕ Fin J) :=
  .normalize (Sum.elim (fun _ => 1) fun _ => .ofReal (Real.log d / J)) (by simp) (by simp [ENNReal.mul_eq_top])

variable {I' Q' α' : Type} {R' : Q' → Type} (L : Layer I R α I' R' α')
/-- The finder: the attacker A under the game L, with L's host for the bit 0 and the host h for the bit 1. -/
def finder (A : Attacker I Q R α) (h : Host L) (o : Q → Bool) (d J : ℕ) : Over L (Option (Bool × Q × L.σ)) :=
  ⟨twin A.S, copy false A.start, fun i => .draw (grid d J) fun j => after (L.first i) fun y =>
    damp (fun b => if b then h else L.host) o (Real.sigmoid (odds d J j)) (A.tree y.1) y.2⟩
/-- The host h answers oracle calls as L's host may, and messages as L's host does. -/
def Twin (h : Host L) (o : Q → Bool) (a : Q' → Bool) (k : ℕ) : Prop :=
  Law.Pointwise o (Sum.elim a fun _ => true) k h ∧ ∀ x s, ¬ o x → h x s = L.host x s
/-- The gap between the chances of an event in the two games. -/
def gap (E : Env Q' R') (i : I') (A : Attacker I Q R α) (h : Host L) (P : α' → Prop) : ℝ :=
  |pr (E.law (L.run A.shadow i)) P - pr (E.law ((withHost L h).run A.shadow i)) P|

/-! ## The claims -/
def Grid : Prop := ∀ d J : ℕ, Real.log d ≤ J → (∀ b, (grid d J (.inl b)).toReal = 1 / (2 + Real.log d)) ∧
  ∀ j, (grid d J (.inr j)).toReal = Real.log d / J / (2 + Real.log d)
/-- The finder has A's slots and layers, each slot a routine of k calls. Its classical calls are those of the game up to its
last step, k more for each classical call of an oracle, and 2 k for each slot of the layer that it measures. -/
def Counts : Prop := Puncture.Each fun L _ i A o c a k q d n => ∀ h D J, Twin L h o a k →
  (finder L A h o D J).Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0 ∧
  ((∀ x, o x → c x) → ∀ mark N, Law.Calls mark (L.first i >>= fun y => (A.tree y.1).skel.serve L.host y.2) N →
    Law.Calls mark ((finder L A h o D J).tree i).skel (N + k * n + 2 * k * q))
/-- The finder sends no more messages below than the game does: a mark off the oracles keeps its count. -/
def Messages : Prop := Puncture.Each fun L _ i A o _ a k _ _ _ => ∀ h D J mark N, Twin L h o a k →
  (∀ y, mark y → ¬ Sum.elim a (fun _ => true) y) → Law.Calls mark (L.first i >>= fun y => (A.tree y.1).skel.serve L.host y.2) N →
  Law.Calls mark ((finder L A h o D J).tree i).skel N
/-- **The damping lemma.** Answers are added by XOR. F b is the chance of a find in a layer (b = true) or at a classical call. -/
def Damping : Prop := Puncture.Each fun L E i A o _ a k _ d _ => ∀ h (J : ℕ) P, Twin L h o a k → (∀ v : A.S.V, v + v = 0) →
  Real.log d ≤ J → let F b := chance L E i (finder L A h o d J) fun r => ∃ y, r = some (b, y)
  gap L E i A h P ≤ (2 + Real.log d) * √(F true) + F false ∧
    gap L E i A h P ≤ (2 + Real.log d) * √(chance L E i (finder L A h o d J) (· ≠ none))
/-- Under each host H below that holds tables, the two hosts differ at the point that the finder outputs, in H's last state. -/
def Differs : Prop := Puncture.Each fun L _ i A o _ a k _ _ _ => ∀ h D J (τ : Type) (H : ∀ y, τ → PMF (_ × τ)) t, Twin L h o a k →
  Still (Sum.elim a fun _ => true) H → ∀ r ∈ (lawWith H ((finder L A h o D J).shadow i) t).support, ∀ y ∈ r.1,
    o y.2.1 ∧ lawWith H (L.host y.2.1 y.2.2) r.2 ≠ lawWith H (h y.2.1 y.2.2) r.2
/-- So the point passes each test w that reads the state and the oracles below and holds, on every table, where the hosts differ. -/
def Sound : Prop := Puncture.Each fun L E i A o _ a k _ _ _ => ∀ h D J (w : _ → L.σ → Prog _ _ Bool) m, Twin L h o a k →
  (∀ x s, Law.Plain (Sum.elim a fun _ => true) (w x s) m) →
  (∀ g x s, o x → fixed g (L.host x s) ≠ fixed g (h x s) → fixed g (w x s) = .pure true) →
  pr (E.law (aside L.ν ((finder L A h o D J).shadow i >>= fun r => r.elim (pure false) fun y => w y.2.1 y.2.2))) (· = true) =
    chance L E i (finder L A h o D J) (· ≠ none)
/-- The same for a set that the state fixes, off which the hosts agree. The finder does not read the set. -/
def Hits : Prop := Puncture.Each fun L E i A o _ a k _ _ _ => ∀ h D J (hit : L.σ → _ → Prop), Twin L h o a k →
  (∀ s x, ¬ hit s x → h x s = L.host x s) →
  chance L E i (finder L A h o D J) (fun r => ∃ y ∈ r, hit y.2.2 y.2.1) = chance L E i (finder L A h o D J) (· ≠ none)
/-- The form with two functions and no host. -/
def Functions : Prop := ∀ (I X Y α : Type) (A : Alg I X Y α) q d n (D : Pair I X Y) (J : ℕ) P, Queries A q d n →
  (∀ v : A.S.V, v + v = 0) → Real.log d ≤ J → |D.pr true A.shadow P - D.pr false A.shadow P| ≤ (2 + Real.log d) *
    √(chance _ .closed () (finder (game D false α) A (game D true α).host (fun _ => true) d J)
      fun r => ∃ y ∈ r, D.F true y.2.2 y.2.1 ≠ D.F false y.2.2 y.2.1)
/-- An attacker that adds answers in any group is first unrolled, through one-to-one codes of the answers in a group of bit
strings. The finder then has 2 q slots in 2 d layers (Counts at the unrolled attacker), whose classical steps are A's. -/
def AnyGroup : Prop := Puncture.Each fun {_ _ _ _ _ _ R _} L E i A o c a k q d n => ∀ (V : Type) [Fintype V] [AddCommGroup V]
  (enc : ∀ x, R x → V) h (J : ℕ) P, Twin L h o a k → (∀ v : V, v + v = 0) → (∀ x, o x → Function.Injective (enc x)) →
  Real.log (2 * d : ℕ) ≤ J → let B := A.unrolled o enc 1
  Fits L E B o c a k (2 * q) (2 * d) n ∧ (∀ j, Alike (B.tree j).skel (A.tree j).skel) ∧
    gap L E i A h P ≤ (2 + Real.log (2 * d : ℕ)) * √(chance L E i (finder L B h o (2 * d) J) (· ≠ none))
/-- At depth 2^64 a constant advantage loses 11 bits, with 64 cells. -/
def Sizes : Prop := Real.log (2 ^ 64 : ℕ) ≤ (64 : ℕ) ∧ 2 ^ 11 < (2 + Real.log (2 ^ 64 : ℕ)) ^ 2 ∧ (2 + Real.log (2 ^ 64 : ℕ)) ^ 2 < 2150
def Claim : Prop := Grid ∧ Counts ∧ Damping ∧ Differs ∧ Sound ∧ Hits ∧ Functions ∧ AnyGroup ∧ Sizes ∧ Messages
end Vrf.Qrom.Damp
