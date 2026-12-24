import QuantumIdealCipher.Square.Setting

/-! # One query in a universe

For each interface, the two worlds give the same answer and keep their databases up to date. So the square closes. This
file puts together Lemmas 12.4 and 12.19 of the paper, on the real and the ideal circuit, with the way around the
square. -/

noncomputable section
namespace QuantumIdealCipher
open Joint Submodule
variable {σ : Shape} {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K K' K₁ K₂ : Submodule F2 V} {s δ H H' : ℕ}

/-! ## What a query does to the distinguisher's knowledge -/

namespace Oracle
variable (O : Oracle σ V) (request : σ.Request) (x : σ.Port → V)

theorem reply_twice : O.reply request (O.reply request x) = x :=
  funext (Sum.rec (fun _ => rfl) fun _ => add_add_cancel_right _ _)

/-- A query at `z` changes what the distinguisher knows from `K₁` to `K₂`. Both contain `z`, and they are the same once
the answer is added. She may have learned the answer, or erased it, or neither. -/
structure Changes (z : Point σ V) (K₁ K₂ : Submodule F2 V) : Prop where
  fg₁ : K₁.FG
  fg₂ : K₂.FG
  in₁ : z.In K₁
  in₂ : z.In K₂
  same : O.learn K₂ z = O.learn K₁ z

theorem changes_reply (fg : K.FG) :
    O.Changes (askedPoint request x) (withWords K x) (withWords K (O.reply request x)) := by
  have le (x : σ.Port → V) : O.learn (withWords K (O.reply request x)) (askedPoint request x) ≤
      O.learn (withWords K x) (askedPoint request x) := by
    refine sup_le (withWords_le (le_sup_left.trans le_learn) ?_) le_sup_right
    rintro (a | l)
    · exact le_learn (mem_withWords x _)
    · exact add_mem (le_learn (mem_withWords x _)) (answer_mem_learn l)
  refine ⟨withWords_fg fg _, withWords_fg fg _, fun _ => mem_withWords x _,
    fun a => mem_withWords (O.reply request x) (.inl a), le_antisymm (le x) ?_⟩
  have back := le (O.reply request x)
  rwa [O.reply_twice] at back

variable {O} {z : Point σ V}

theorem Changes.fg (h : O.Changes z K₁ K₂) : (O.learn K₁ z).FG := learn_fg h.fg₁

theorem Changes.le (h : O.Changes z K₁ K₂) : K₂ ≤ O.learn K₁ z := le_learn.trans h.same.le

/-- The simulator does not see a query to the cipher, and need not: its table stays right. -/
theorem Changes.ideal_eq {z : Point net.cipherShape V} (h : F.cipher.Changes z K₁ K₂) (generic : Generic F) :
    ideal F K₂ = ideal F K₁ := by
  rw [← generic.ideal_learn_cipher h.fg₂ h.in₂, h.same, generic.ideal_learn_cipher h.fg₁ h.in₁]

end Oracle

/-! ## Closing the square -/

/-- The closure of the real database fits in a table, and the real table has room for one more evaluation of the
network. -/
structure Roomy (F : Oracle net.roundShape V) (K : Submodule F2 V) (s : ℕ) : Prop where
  fits : FitsIn F K s
  real : (F.held K).ncard + 2 * net.r ≤ s

theorem Roomy.mono (h : Roomy F K' s) (le : K ≤ K') : Roomy F K s := by
  have fewer := Set.ncard_le_ncard (F.held_mono le) (h.fits.generic.held_finite h.fits.fg)
  exact ⟨h.fits.mono le, (Nat.add_le_add_right fewer _).trans h.real⟩

/-- What the condition of the guard has to provide for a query that leads from `K₁` to `K₂`, where `K` contains both. -/
structure Joint.Advances (J : Joint net) (next : Condition net) (F : Oracle net.roundShape V)
    (K₁ K K₂ : Submodule F2 V) (H H' : ℕ) : Prop where
  roomy : Roomy F K J.cells
  height : J.HeightAtMost F K₁ H
  /-- The condition of the next guard. It may use the bound on the height that the square provides. -/
  next : J.HeightAtMost F K₂ H' → next F K₂

theorem Joint.Advances.closes {J : Joint net} {P : Type} [Fintype P] [DecidableEq P] {x x' : P → V} {ok : Condition net}
    {Ψ g g' real ideal} (h : J.Advances ok F (withWords K x) K' (withWords K x') H H')
    (le : withWords K x ≤ K') (le' : withWords K x' ≤ K') (converts : Converts Ψ δ) (next : Recognizes g' ok)
    (there : RealAnswer real F K x x') (back : RealAnswer real F K x' x)
    (answer : IdealAnswer ideal F K x x' H H') (room : H' + δ ≤ J.pool) {X : J.Contents V}
    (hX : X.IsReal (F.held (withWords K x))) : Closes ⟨Ψ, g, g', real, ideal⟩ F K x X := by
  have fits' := h.roomy.fits.mono le'
  obtain ⟨height, around⟩ :=
    converts.around (sq := ⟨Ψ, g, g', real, ideal⟩) (h.roomy.fits.mono le) fits' there back answer h.height room hX
  obtain ⟨X', hX', moves⟩ := there X hX
  exact ⟨around, x', _, moves, next.complete fits'.generic fits'.fg hX' (h.next height)⟩

/-! ## The four circuits -/

/-- The same world, in a larger memory. -/
def World.place {Z P Z' P' C W R O C' W' : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] [Fintype W]
    [DecidableEq W] [Fintype O] [Fintype W'] [DecidableEq W'] (w : World Z P Z' P' C W) (p : Placement C W R O C' W') :
    World Z P Z' P' C' W' :=
  ⟨fun z => (w.round z).place (p.withQuery P), fun z => (w.cipher z).place (p.withQuery P')⟩

namespace Setting
variable (S : Setting net) {Z : Type} (request : Z → net.roundShape.Request) (sim : Z → S.Answer)

/-- The real world in the joint memory. -/
def real : World Z net.roundShape.Port net.cipherShape.Request net.cipherShape.Port S.joint.Control S.joint.Register :=
  (realWorld net S.cells request id).place S.realView.placement

/-- The ideal world in the joint memory. -/
def ideal : World Z net.roundShape.Port net.cipherShape.Request net.cipherShape.Port S.joint.Control S.joint.Register :=
  (idealWorld S.cipherCells sim id).place S.idealView.placement

variable {S request sim}

theorem real_round {z x x'} (roomy : Roomy F (withWords K x) S.cells) (reply : F.reply (request z) x = x') :
    RealAnswer ((S.real request).round z) F K x x' := by
  subst reply
  have room : (F.held (withWords K x)).ncard < S.cells :=
    (Nat.lt_add_of_pos_right (Nat.mul_pos two_pos (NeZero.pos net.r))).trans_le roomy.real
  exact realAnswer_of_moves fun _ shows => realWorld_round_moves request id z shows room

theorem real_cipher {z x x'} (roomy : Roomy F (withWords K x) S.cells) (reply : F.cipher.reply z x = x') :
    RealAnswer ((S.real request).cipher z) F K x x' := by
  subst reply
  exact realAnswer_of_moves fun _ shows => realWorld_cipher_moves request id z shows roomy.real

theorem ideal_round {z x m} (simulates : S.storage.Simulates (sim z) (request z) m H H')
    (fits : FitsIn F (withWords K x) S.cells) (fg : K.FG)
    (small : IdealFits F (F.learn (withWords K x) (askedPoint (request z) x)) m)
    (cells : S.cells + (sim z).queries ≤ S.cipherCells) (pool : H' ≤ S.pool) :
    IdealAnswer ((S.ideal sim).round z) F K x (F.reply (request z) x) H H' := by
  refine idealAnswer_of_moves (fun own table holds shows => ?_) pool
  obtain ⟨own', holds', moves⟩ := simulates.moves fits.generic fg small holds
  have served := idealWorld_round_moves (s := S.cipherCells) (r := table) sim id net.bounds.1 moves
  rw [holds.namedSpan_eq, holds'.namedSpan_eq] at served
  exact ⟨own', holds', served shows ((Nat.add_le_add_right fits.idealCiphers _).trans cells)⟩

theorem ideal_cipher {z x} (fits : FitsIn F (withWords K x) S.cells) (fg : K.FG) (cells : S.cells < S.cipherCells)
    (pool : H ≤ S.pool) : IdealAnswer ((S.ideal sim).cipher z) F K x (F.cipher.reply z x) H H := by
  refine idealAnswer_of_moves (fun own table holds shows => ?_) pool
  have served := idealWorld_cipher_moves (s := S.cipherCells) (O := F.cipher) (K := K) (x := x) (m := own) (r := table)
    sim id net.bounds.1 z
  rw [holds.namedSpan_eq] at served
  rw [idealCiphers, (F.cipher.changes_reply z x fg).ideal_eq fits.generic]
  exact ⟨own, holds, served shows (fits.idealCiphers.trans_lt cells)⟩

end Setting
end QuantumIdealCipher
