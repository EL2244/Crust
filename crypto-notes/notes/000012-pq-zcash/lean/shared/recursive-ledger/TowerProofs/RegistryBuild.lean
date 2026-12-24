import TowerProofs.ProgramClient
import TowerProofs.KeccakBodyAgree
import TowerProofs.LastEntry
import TowerProofs.OneProofDesignTheorem
/-! A Build from a registry of validated programs: circuit = check discharges nodeRows and nodeCert of HypW. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TowerProofs.SlotProgramsModel
open TowerProofs.BlakeCipher Leaf
theorem reads_all {n0} {Φ : Tree n0 → Prop} (h : ∀ l i k, (∀ s, Φ (k s)) → Φ (.read l i k)) (z : Φ .rej) {l nb k} (g : ∀ w, Φ (k w)) : ∀ r acc, Φ (reads l nb r acc k)
  | [], _ => g _
  | _ :: r, _ => h _ _ _ fun _ => by split; exacts [z, reads_all h z g r _]
theorem iop_mute {n0 VT tv ns} : ∀ p e nr S, mute p = true → (iop (n0 := n0) VT tv ns p e nr S).Mute
  | .fin :: _, _, _, _, _ => trivial
  | .ar i :: p, e, _, _, h => by rw [iop]; split; exacts [iop_mute p _ _ _ h, trivial]
  | .opn .. :: p, _, _, _, h => reads_all (fun _ _ _ => id) trivial (fun _ => iop_mute p _ _ _ h) _ _
theorem iop_ends {n0 VT tv ns} : ∀ p e nr S, ends p = true → (iop (n0 := n0) VT tv ns p e nr S).EndsM
  | .ar i :: p, e, _, _, h => by rw [iop]; split; exacts [iop_ends p _ _ _ h, trivial]
  | .dig .. :: _, _, _, _, _ | .ini .. :: _, _, _, _, _ => trivial
  | .snd :: p, _, _, _, h | .cns _ :: p, _, _, _, h => fun _ => iop_ends p _ _ _ h
  | .stm :: p, _, _, _, h => fun _ => by beta_reduce; split; exacts [trivial, iop_ends p _ _ _ h]
  | .com :: p, _, _, _, h => iop_ends p _ _ _ h
  | .coin _ :: p, _, _, _, h => fun _ => ((Bool.or_eq_true _ _).mp h).symm.imp (iop_ends p _ _ _) (iop_mute p _ _ _)
  | .opn .. :: p, _, _, _, h => reads_all (fun _ _ _ => id) trivial (fun _ => iop_ends p _ _ _ h) _ _
theorem k_mute {κ VT n} : ∀ p v nz cap sj sd, KeccakPrograms.mute p = true → (KeccakPrograms.iop (π := κ) VT n p v nz cap sj sd).Mute
  | [], _, _, _, _, _, _ => trivial
  | .ar i :: p, _, _, _, _, _, h => by cases i <;> simp only [KeccakPrograms.iop] <;> first | exact k_mute p _ _ _ _ _ h | (split <;> first | exact k_mute p _ _ _ _ _ h | trivial)
  | .seed _ :: p, _, _, _, _, _, h => k_mute p _ _ _ _ _ h
  | .stm _ :: p, _, _, _, _, _, h => by rw [KeccakPrograms.iop]; split; exacts [trivial, k_mute p _ _ _ _ _ h]
  | .qry .. :: p, _, _, _, _, _, h => fun _ => by beta_reduce; split; exacts [trivial, k_mute p _ _ _ _ _ h]
theorem k_ends {κ VT n} : ∀ p v nz cap sj sd, KeccakPrograms.ends p = true → (KeccakPrograms.iop (π := κ) VT n p v nz cap sj sd).EndsM
  | .ar i :: p, _, _, _, _, _, h => by cases i <;> first | cases h | (simp only [KeccakPrograms.iop]; first | exact k_ends p _ _ _ _ _ h | (split <;> first | exact k_ends p _ _ _ _ _ h | trivial))
  | .seed _ :: p, _, _, _, _, _, h => k_ends p _ _ _ _ _ h
  | .stm _ :: p, _, _, _, _, _, h => by rw [KeccakPrograms.iop]; split; exacts [trivial, k_ends p _ _ _ _ _ h]
  | .qry .. :: p, _, _, _, _, _, h => fun _ => by beta_reduce; split; exacts [trivial, k_ends p _ _ _ _ _ h]
  | .cap _ :: p, _, _, _, _, _, h => fun _ => by simp only []; split <;> exact fun _ => .inl (k_ends p _ _ _ _ _ h)
  | .step .. :: p, _, _, _, _, _, h => fun _ _ => ((Bool.or_eq_true _ _).mp h).symm.imp (k_ends p _ _ _ _ _) (k_mute p _ _ _ _ _)
theorem ends_bind {M C S α β} {g : α → IOP M C S β} (h : ∀ a, (g a).Mute) (p : IOP M C S α) : (p.Mute → (p.bind g).Mute) ∧ (p.EndsM → (p.bind g).EndsM) := by
  induction p with
  | ret a => exact ⟨fun _ => h a, nofun⟩
  | rej => exact ⟨id, id⟩
  | send _ _ i => exact ⟨nofun, fun e m => (i m).2 (e m)⟩
  | commit _ _ i => exact ⟨nofun, i.2⟩
  | coin _ _ i => exact ⟨nofun, fun e c => (e c).imp (i c).2 (i c).1⟩
  | read _ _ _ i => exact ⟨fun e s => (i s).1 (e s), fun e s => (i s).2 (e s)⟩
theorem treeK_ends {κ n l nh c} (h : KeccakPrograms.ends l = true) : (ReferenceVerifier.treeK (π := κ) n l nh c).EndsM := (ends_bind (fun a => by unfold ReferenceVerifier.finK; split <;> trivial) _).2 (k_ends _ _ _ _ _ _ h)
/-- one client of a node: committed bits and public words (slot form), or lanes, public words and wires (circuit format); certificates by call -/
structure Cl (Cert : Type) where
  W : Rows.Client
  pub : Nat → Q
  (ln lp : Nat → TowerField.K)
  val : Nat → Q
  cert : Nat → Cert
variable {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : Nat} {Cert : Type} (b : Build π n0 Cert)
/-- P f = the lane program of format f, top f its text; body f, par f, ns f = the verifier of f; for rank 1, KP (lf f) = the leaf's verifier program, kv its term -/
structure Rgs (κ : FamilyFormats.Par) where
  VT : Array (Array Q)
  tv : Nat → List (List Q) → Q
  bv : Nat → Nat
  P : b.N.X → Prog
  top : b.N.X → Top
  body : b.N.X → List HI
  par : b.N.X → List Q
  ns : b.N.X → Nat
  E : b.N.X → List (Tab (List TowerField.K)) → b.α → List (Cl Cert)
  VK : (FamilyFormats.St × FamilyFormats.St) × Cert → Prop
  M : FamilyFormats.KFm κ
  lf : b.N.X → M.X
  KP : M.X → KeccakPrograms.Prog
  kv : M.X → List KeccakPrograms.HI
  /-- the leaf's reference: events, number of hints, checks -/
  kr : M.X → List KeccakPrograms.HI × Nat × List ReferenceVerifier.Ins
  LW : Type
  LE : M.X → List (Tab (List TowerField.K)) → List Q × List Q → LW
  LV : M.X → List Q × List Q → LW → Prop
  Lg : M.X → LW → List (Gt Cert)
  D0 : Finset (FamilyFormats.St × FamilyFormats.Cell κ)
namespace Rgs
variable {b} (r : Rgs b κ)
def gates (f : b.N.X) (w : List (Cl Cert)) : List (Gt Cert) := w.flatMap fun c => (List.range ((r.P f).ct.size * 2 ^ (r.P f).inb * 2)).filterMap fun i =>
  (r.P f).ct[ctq (r.P f).inb i]?.map fun d => (Rows.gate (c.W.cal i) d, c.cert i)
def kg (f : b.N.X) (w : List (Cl Cert)) : List ((FamilyFormats.St × FamilyFormats.St) × Cert) := match b.R.kind f with
  | .r1 => w.flatMap fun c => (List.range (r.KP (r.lf f)).ncall).map fun i => (KeccakPrograms.gate c.ln i, c.cert i)
  | _ => []
def Row (f : b.N.X) (g : Dg) (c : Cl Cert) (o : List Dg) : Prop := (b.R.kind f = .r1 ∧ o = [⟨c.lp 0, c.lp 1, c.lp 2, c.lp 3⟩] ∧ (r.KP (r.lf f)).Sat c.ln c.lp c.val) ∨
  b.R.kind f ≠ .r1 ∧ o = own c.pub (b.R.kind f) ∧ Regy.com g (b.R.kind f) = Regy.com (dg (c.pub 1) (c.pub 2)) (b.R.kind f) ∧ (r.P f).Sat (wd c.W c.pub) ∧ (r.P f).Tru r.tv (wd c.W c.pub)
/-- the relation that a node proves -/
def Valid (f : b.N.X) (a : b.α) (w : List (Cl Cert)) : Prop :=
  (∃ g os, b.st a = Regy.com g (b.R.kind f) ++ List.flatten os ∧ os.length = b.R.nc f ∧ List.Forall₂ (r.Row f g) w os) ∧ (∀ g ∈ r.gates f w, b.V g) ∧ ∀ g ∈ r.kg f w, r.VK g
@[reducible] def build : Build π n0 Cert := { b with W := List (Cl Cert), E := r.E, Valid := r.Valid, gates := r.gates }
@[reducible] noncomputable def leaf : KL κ (Gt Cert) := ⟨r.M, List Q × List Q, r.LW, fun f => ReferenceVerifier.treeK (r.M.ncap f) (r.kr f).1 (r.kr f).2.1 (r.kr f).2.2, r.LE, fun _ _ => True, r.LV, r.Lg,
  fun a => ⟨KeccakPrograms.lo (a.1.getD 0 0), KeccakPrograms.lo (a.1.getD 1 0), KeccakPrograms.lo (a.1.getD 2 0), KeccakPrograms.lo (a.1.getD 3 0)⟩, r.D0⟩
/-- every child verifier inside top f is the registered one -/
def Kids (f : b.N.X) (k : Kid) : Prop := ∀ fd par ch, Sel k fd par → b.N.fd ch = d2 fd.1 fd.2 → b.R.rank ch < b.R.rank f ∧ k.ns = r.ns ch ∧ k.body = r.body ch ∧ par.drop 1 = r.par ch
def kids : Top → List (Kid × Bool)
  | .m k | .x k _ | .v k _ | .C k => [(k, false)]
  | .H k _ z => [(k, z)]
  | .y k _ _ _ _ c _ => (k, false) :: c.toList.map (·, false)
  | _ => []
/-- acceptance by the body's tree is acceptance by the registered verifier b.p (trivial if b.p is that tree; ReferenceVerifier.ref_ex for a tree that follows the reference) -/
def Br : Prop := ∀ B f a, (∀ z y y', B (z, y) → B (z, y') → y = y') → Ex B b.N f (iop r.VT r.tv (r.ns f) (r.body f) (r.par f).toArray 0 []) (b.N.fd f) [] 0 [] [] a →
  ∃ a', Ex B b.N f (b.p f) (b.N.fd f) [] 0 [] [] a' ∧ b.st a' = toD a.1
/-- the compiled checks and the model's parameters -/
structure Chk : Prop where
  node : ∀ f, b.R.kind f ≠ .r1 → (r.P f).view = r.VT ∧ (∃ (σ : Type) (A : Adv σ) (s : σ), check (r.P f) A s ((r.top f).pg r.bv) = true) ∧ (r.top f).Ok b.N r.VT ∧
    Mt b.c (fun _ => True) ⟨r.VT, r.tv, fun _ => 0⟩ b.R (fun _ _ => True) (b.R.kind f) (r.top f) ∧ ∀ k ∈ kids (r.top f), k.2 = false ∧ r.Kids f k.1
  br : r.Br
  bit : bitOk r.VT r.bv = true
  leaf : ∀ f, 0 < r.M.ncap f ∧ ∃ hh nb, (∀ i, r.M.ix f i = i ∧ r.M.hh f i = hh + 1 ∧ r.M.nb f i = nb) ∧ KeccakPrograms.okK (r.KP f).VT κ.kf (FamilyFormats.TL κ) (r.M.ncap f) hh nb κ.J κ.hd (r.kv f) 0 0 0 false = true ∧
    (∃ VT vid ptr, ReferenceVerifier.agreeK (r.KP f).VT VT vid ptr (r.kv f) (r.kr f).1 (r.kr f).2.1 (r.kr f).2.2 = true) ∧
    ∃ (σ : Type) (A : Adv σ) (s : σ), KeccakPrograms.check (r.KP f) A s (KeccakPrograms.start κ.kf (FamilyFormats.TL κ) ((r.M.cid f).l.map KeccakPrograms.e) (r.kv f)) = true
  phi : ∃ ψ : F2 →+* b.c.F, ∀ x y, b.c.φ (dg x y) = ψ (φ (x, y))
  dig : 65536 ≤ b.H.N ∧ (∀ t < 65536, b.H.dn (b.c.nm t) = some (ctr t 6 0)) ∧ ∀ n, b.H.iv n = ivD n
variable {r}
theorem mt_imp {c' B B' ϖ ϖ'} {R : Regy b.N.X} {Kd Kd' k t} (m : Mt c' B ϖ R Kd k t) (h : ∀ c ∈ kids t, ∀ chs rk, Kof B ϖ Kd chs rk c.1 c.2 → Kof B' ϖ' Kd' chs rk c.1 c.2) : Mt c' B' ϖ' R Kd' k t := by
  unfold Mt at m; split at m
  exacts [⟨h _ (.head _) _ _ m.1, m.2⟩, ⟨h _ (.head _) _ _ m.1, m.2⟩, m, m, ⟨h _ (.head _) _ _ m.1, m.2⟩, ⟨h _ (.head _) _ _ m.1, m.2⟩, ⟨h _ (.head _) _ _ m.1, h _ (.tail _ (.head _)) _ _ m.2.1, m.2.2⟩, ⟨h _ (.head _) _ _ m.1, m.2⟩,
    ⟨h _ (.head _) _ _ m.1, m.2⟩, h _ (.head _) _ _ m, ⟨h _ (.head _) _ _ m.1, m.2⟩, m.elim]
theorem rows (C : r.Chk) {B Vt f a w} (fn : ∃ h : Rows.In → Cell π, ∀ e, B e → h e.1 = e.2) (v : r.Valid f a w) (hg : ∀ g ∈ r.gates f w, prim π B g.1) (hk : ∀ g ∈ r.kg f w, Vt g.1) :
    b.R.Rel b.c (b.Is B) (fun ch S => b.R.rank ch < b.R.rank f ∧ r.build.Nd B ch S) (Build.LfC r.leaf Vt) f (b.st a) := by
  obtain ⟨⟨g, os, e, n, F⟩, -⟩ := v
  refine ⟨g, os, e, n, fun o m => ?_⟩
  obtain ⟨c, mc, x⟩ : ∃ c ∈ w, r.Row f g c o := by
    clear e n hg hk; induction F with
    | nil => cases m
    | cons h _ ih => exact (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, e ▸ h⟩) fun m => (ih m).imp fun _ x => ⟨.tail _ x.1, x.2⟩
  obtain ⟨k, rfl, s⟩ | ⟨k, rfl, q, s, t⟩ := x
  · obtain ⟨h0, hh, nb, hN, ok, ⟨_, _, _, ag⟩, σ, A, u, ch⟩ := C.leaf (r.lf f)
    obtain ⟨y, x⟩ := KeccakPrograms.leaf_ex hN h0 ch ok s (fun i l => hk (_, c.cert i) (by simp only [kg, k]; exact List.mem_flatMap.2 ⟨c, mc, List.mem_map.2 ⟨i, List.mem_range.2 l, rfl⟩⟩)) default
    obtain ⟨y, x⟩ := ReferenceVerifier.agreeK_sound ag x
    rw [k]; exact ⟨_, rfl, _, _, x, trivial, by simp [KeccakPrograms.lo_e]⟩
  · obtain ⟨vt, ⟨σ, A, u, ch⟩, ok, mt, kd⟩ := C.node f k
    obtain ⟨ψ, hφ⟩ := C.phi
    have sm := client_sem (B := prim π B) ch (vt ▸ C.bit) (vt ▸ ok) c.W c.pub s t fun i d e => hg (_, c.cert i) (List.mem_flatMap.2 ⟨c, mc, List.mem_filterMap.2 ⟨i, List.mem_range.2 (by
      have := (Array.getElem?_eq_some_iff.1 e).1
      rw [← Nat.div_lt_iff_lt_mul (by omega), ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; unfold ctq at this; omega), by rw [e]; rfl⟩⟩)
    rw [vt] at sm
    have := sem_client (R := b.R) (Is := b.Is B) (Kd := fun ch S => b.R.rank ch < b.R.rank f ∧ r.build.Nd B ch S) (Lf := Build.LfC r.leaf Vt) hφ (fun t w x y d => by
      have := C.dig.1; have l := fl_len w; have := d.2.2
      simp only [Build.Is, HP.dom, HP.prog, C.dig.2.1 t d.2.2.2.2, C.dig.2.2, show (fl w).length / 2 = w.length by omega]
      exact ⟨by omega, d.2.1⟩) (mt_imp mt fun k m chs rk K => ⟨K.1, K.2.1, K.2.2.1, fun fd par ch S y s e x _ => by
        obtain ⟨a1, a2, a3, a4⟩ := (kd k m).2 fd par ch s e
        rw [(kd k m).1]
        rw [a2, a3, a4] at x; exact ⟨a1, C.br _ _ _ (fun z y y' ⟨e, m, u, v⟩ ⟨e', m', u', v'⟩ => (outp z.cv).injective (by
          obtain ⟨h, fn⟩ := fn; rw [← v, ← v', ← fn e m, ← fn e' m', u, u'])) x⟩⟩) sm
    revert this q; cases b.R.kind f <;> intro q this <;> first | exact this | (cases q; exact this)
/-- The remaining hypotheses: round-by-round soundness of the trees, the leaf's relation, the typing of the registry. -/
theorem hypW (C : r.Chk) {ε} (n : ∀ f, (r.build.p f).Safe ε (fun T a => r.Valid f a (r.E f T a)) []) (l : ∀ f, (r.leaf.p f).Safe ε (r.leaf.Φ f) [])
    (lc : ∀ f a w, r.LV f a w → ∀ g ∈ r.Lg f w, b.V g) (lr : ∀ h B Iss f a w, (∀ e, B e → h e.1 = e.2) → (r.build.on r.leaf).sys.Fn B Iss → r.LV f a w → (∀ g ∈ r.Lg f w, Iss g) →
      b.c.Item ((r.build.on r.leaf).sys.m.env h Iss) ((r.build.on r.leaf).sys.m.Q h B) (r.leaf.lst a)) (wt : ∀ f, b.R.WT f) (ws : ∀ f, b.R.WS f) (fit : Fit b.H b.c b.R.auto) :
    Build.HypW r.build r.leaf (fun f w => (r.kg f w).map (·.1)) (fun B _ => r.build.Nd B) (Build.LfC r.leaf) ε :=
  ⟨n, l, fun _ _ _ v => v.2.1, lc, fun _ _ _ _ _ _ fn v g k => rows C fn.fn v (fun x m => fn.iss x (g x m)) fun x m => k _ (List.mem_map_of_mem m), lr, wt, ws, fit⟩
#print axioms hypW
#print axioms iop_ends
#print axioms k_ends
end Rgs
end TowerProofs.SlotProgramsModel
