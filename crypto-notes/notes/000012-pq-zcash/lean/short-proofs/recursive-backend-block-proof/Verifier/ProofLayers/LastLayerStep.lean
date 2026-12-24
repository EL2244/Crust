import Verifier.ProofLayers.LastLayerSafety
import Verifier.ProofLayers.KeccakMiddleSoundness
import Verifier.ProofLayers.RandomOracleChain
/-! Soundness of the last layer of the byte-level verifier, with G_0 a random function. -/
open Finset
namespace TerminalVerifier
open SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers FieldLiftQuotients KeccakLayerWeights
def lpOf (a : Next × Ch) : LP := a.2.par.ly[a.2.ly]!
def cOf (a : Next × Ch) : Circ := circ (lpOf a) a.1.jobs a.1.extra (shape (lpOf a) a.1.jobs)
/-- statements whose last layer has the certified shape s; every clause is a test on numbers -/
def Cls (s : TerminalLayers.Sh) (st : Bool) (a : Next × Ch) : Prop := let p := lpOf a; let hs := steps (p.v "ra") 1 64 0 (extOf p).K.s
  a.2.ly + 1 = a.2.par.ly.size ∧ p.i "L" ≤ 32 ∧ 1 ≤ p.i "k2" ∧ Shp s st a.2 p (extOf p) (foOf p) (rOf p (cOf a).W) ∧
    TerminalLayers.Steps 1 (extOf p).K.s hs ∧ ∀ x ∈ hs, x.1 ≤ 9999
theorem fs_s (p) : (fsOf p).s = p.i "s" := by unfold fsOf; split; exacts [.symm ‹_›, rfl]
/-- o = the values of the last layer's run on the events l; from o and the table the extractor names symbols; the In and Out that their bits give are true Keccak-f calls and meet the system -/
def Goal (s : TerminalLayers.Sh) (a : Next × Ch) (T : Tb) (l : List Ev) : Prop := let p := lpOf a; let B := shape p a.1.jobs
  ∃ (_ : Fact ((extOf p).ok = true)) (_ : Fact ((fsOf p).ok = true)) (hb : 1 ≤ p.i "k2") (G : Good p true a.1.jobs a.1.extra B) (D : Lg' × D4) (pos col o c : _),
    Run D.1 (finBody (cOf a) (extOf p) (fsOf p) (foOf p) p (rOf p (cOf a).W) pos col) (a.2.at D) l o c ∧
    Got (E := extOf p) (r := rOf p (cOf a).W) (foOf p) hb s.a (fun n => (T n).map fun e => (e.1, e.2.map (·.toUInt32)))
      (Wit (extOf p).K G (fs_s p) fun x => (x.1 * p.i "k2" + x.2.1) * ((extOf p).k / (extOf p).D) + x.2.2) o
theorem ix_inj {a b c : ℕ} : Function.Injective fun x : Fin a × Fin b × Fin c => (x.1 * b + x.2.1) * c + x.2.2 := fun x y e =>
  (Equiv.prodAssoc ..).symm.injective ((finProdFinEquiv.prodCongr (.refl _)).injective (finProdFinEquiv.injective (Fin.ext (by simp at e ⊢; linarith))))
variable {s : TerminalLayers.Sh} {st : Bool} (ok : s.ok) (cl : s.Closed st)
include ok cl
theorem ct_ex (a T) : let p := lpOf a; ∃ ct : CT Prop, Cls s st a → ct.Safe (1 / 2 ^ 132) id ∧
    ((irrL (p.i "L") (p.i "t") (tapN (0 :: p.v "m0").toArray) = true ∧ (extOf p).ok = true ∧ (fsOf p).ok = true) ∧ Good p true a.1.jobs a.1.extra (shape p a.1.jobs) →
      ∀ (B : Lg' × D4) pos col l b c', Opd (foOf p) (fun n => (T n).map fun e => (e.1, e.2.map (·.toUInt32))) (pos, col) →
      Run B.1 (finBody (cOf a) (extOf p) (fsOf p) (foOf p) p (rOf p (cOf a).W) pos col) (a.2.at B) l b c' → ∃ v, ct.walk .empty l = .ret v ∧ (v → Goal s a T l)) := by
  intro p
  by_cases h : Cls s st a ∧ (irrL (p.i "L") (p.i "t") (tapN (0 :: p.v "m0").toArray) = true ∧ (extOf p).ok = true ∧ (fsOf p).ok = true) ∧
    Good p true a.1.jobs a.1.extra (shape p a.1.jobs)
  swap
  · exact ⟨.rej, fun x => ⟨trivial, fun y => (h ⟨x, y⟩).elim⟩⟩
  obtain ⟨⟨t, -, hb, sh, h1, h9⟩, ⟨i, k1, k2⟩, G⟩ := h
  have k1 := Fact.mk k1; have k2 := Fact.mk k2
  have L : ∀ f [Fact (GF.ok f = true)], Last (1 / 2 ^ 132) a.2 f := fun f _ => ⟨t, by rw [sh.1], last_bal f⟩
  obtain ⟨A, a1, a2⟩ := mid_lab _ G (fs_s p) (fun x : Fin (rOf p (cOf a).W) × Fin (p.i "k2") × Fin ((extOf p).k / (extOf p).D) => (x.1 * p.i "k2" + x.2.1) * ((extOf p).k / (extOf p).D) + x.2.2) h1
  obtain ⟨ct, u, v⟩ := fin_safe hb ok cl sh i (mid_sound _ G _ _ h1) a1 a2 (mid_ref _ G _ _ h1 (L _) (L _) rfl rfl ix_inj rfl h9) fun n => (T n).map fun e => (e.1, e.2.map (·.toUInt32))
  exact ⟨ct, fun _ => ⟨u, fun _ B pos col l' b c' x y => (v B pos col l' b c' x y).imp fun _ => .imp_right fun z w => ⟨k1, k2, hb, G, B, pos, col, b, c', y, z w⟩⟩⟩
noncomputable def fits : Fits Prop (1 / 2 ^ 132) (Cls s st) (Goal s) where
  P := id
  ct a T := (ct_ex ok cl a T).choose
  fo a := foOf (lpOf a)
  L a := (lpOf a).i "L"
  r a := rOf (lpOf a) (cOf a).W
  q a := (lpOf a).i "q"
  safe a T h := ((ct_ex ok cl a T).choose_spec h).1
  pos a h := ⟨rfl, h.2.1⟩
  walk a sid B l x c' h r := by
    obtain ⟨_, _, C, _, rfl, r1, r2⟩ := r.bind
    obtain ⟨rfl, rfl, rfl, G⟩ := make_r (c := { a.2 with sid }) h.1 r1
    obtain ⟨k, l1, l2, y, c1, _, rfl, u, v⟩ := run_last (p := lpOf a) (c := { a.2 with sid }) h.1 rfl r2
    refine ⟨l1, l2, y, c1, rfl, u, fun T e s1 s2 o z => ((ct_ex ok cl a T).choose_spec h).2 ⟨k, G⟩ (B, sid) _ _ _ _ _ ⟨o.imp ne_of_lt, fun i w => ?_⟩ (e ▸ v)⟩
    have w' : i < y.2.size := by rw [s2, ← s1]; exact w
    obtain ⟨n, j, lj, e⟩ := z (y.1[i], y.2[i]) (List.mem_iff_getElem.2 ⟨i, by simp [w']; exact w, by simp⟩)
    exact ⟨by simpa [show i < y.1.size from w] using n, ⟨j, lj⟩, by simp [show i < y.1.size from w, w', e]⟩
/-- **Soundness of the last layer.** The statement is that of Fits.fin_rom (RandomOracleChain.lean) at ε = 2^-132.

Let s be a shape with s.ok and s.Closed st, and Pl a class of lists with Sep Pl. Let G_0 be a uniform function and H any
function for the other parts of G. Let A be any program that outputs a list, a table and a proof, where A and the
verifier together make at most Q queries. Consider the event that the verifier accepts, the list is in Pl and the last
layer has the shape s (Cls), and yet no transcript in the log of queries meets Goal: that the extractor finds true
Keccak-f calls that satisfy the generated system. Its probability is at most Q (2^-132 + 3 / 2^256) + 2 Q^2 / 2^256. -/
theorem fin_step {H img Pl} (sp : Sep Pl) (A) {Q} : type_of% ((fits ok cl).fin_rom (H := H) (img := img) sp (by positivity) A (Q := Q)) := (fits ok cl).fin_rom sp (by positivity) A
end TerminalVerifier
#print axioms TerminalVerifier.fin_step
