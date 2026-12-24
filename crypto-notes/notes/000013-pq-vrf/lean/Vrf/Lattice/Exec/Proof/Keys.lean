import Vrf.Lattice.Exec.Proof.Ring
import Vrf.Lattice.Exec.Proof.Streams
/-! # Keys -/
namespace Vrf.Lattice.Exec
open Common
variable {P : Params} {H : Hash} {g : Bytes → P.Stream}

section
variable {Z α β : Type} {V : Z → Type} {t : (z : Z) → V z}
theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed t (p >>= f) = (fixed t p).bind fun a => fixed t (f a) := by
  change fixed t (p.bind f) = _
  induction p with
  | ret a => simp [Prog.bind, fixed]
  | draw p k ih => simp [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask x k ih => simp [Prog.bind, fixed, ih]
theorem fixed_pure (a : α) : fixed t (pure a : Prog Z V α) = .pure a := rfl
theorem fixed_map (p : Prog Z V α) (f : α → β) : fixed t (f <$> p) = (fixed t p).bind fun a => .pure (f a) := fixed_bind p _
theorem fixed_call (x : Z) : fixed t (call x) = .pure (t x) := rfl
theorem fixed_each (n : ℕ) (f : Fin n → Prog Z V α) (v : Fin n → α) (h : ∀ i, fixed t (f i) = .pure (v i)) :
    fixed t (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, fixed_bind, h, PMF.pure_bind, fixed_bind, ih _ (fun i => v i.succ) fun i => h _, PMF.pure_bind, fixed_pure]
    exact congrArg _ (Fin.cons_self_tail v)
end
theorem fixed_xof (tag data) : fixed g (xof P tag data) = .pure (g (xofIn P tag data)) := rfl
theorem fixed_hash (pk x tag data) : fixed g (hash P pk x tag data) = .pure (g (hashIn P pk x tag data)) := rfl
theorem fixed_shared (hs : Serves P H g) {A} (h : shared P H = some A) : fixed g (Lattice.shared P) = .pure A := by
  rw [Lattice.shared, fixed_map, fixed_each _ _ _ fun i => fixed_xof _ _, PMF.pure_bind, shared_eq hs h]

theorem make_K {r n n' : ℕ} (q b : ℕ) (K : Layer r n n') : (Fast.make q b K).K = K := rfl
theorem phase_zero {r n n' : ℕ} (K : Layer r n n') (z : Vec n') : K.phase 0 z = K.A.app z := by
  funext a i; rw [Layer.phase, zero_mul, zero_add]
theorem layer_K {r n n' : ℕ} (q : ℕ) (A : Mat r n n') (M e : Blocks r n) (s : Vec n') : (layer P q A M e s).K = .make q A M e s := by
  unfold layer Layer.make; simp only [make_K, view_tabB, view_phase, phase_zero]
theorem view_make (A : Shared P) (S : Secrets P) : (FastHead.make A S).view = Head.make A S := by
  simp [FastHead.make, FastHead.view, Head.make, layer_K]
theorem encodeT_eq {r n : ℕ} (q : ℕ) (t : Blocks r n) : encodeT q t = Lattice.encodeT q t := by rw [encodeT, pack_eq]; rfl
theorem headBytes_eq (K : Head P) : headBytes K = K.bytes := by simp only [headBytes, encodeT_eq, Head.bytes]

theorem keygen : Keygen := fun P H g hs seed k h => by
  simp only [expandSeed, expandSeedWith, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨A, hA, S, hS, a7, h7, rfl⟩ := h
  simp only [Lattice.expandSeed, fixed_bind, fixed_xof, PMF.pure_bind, fixed_shared hs hA, fixed_pure]
  refine ⟨_, rfl, ?_⟩
  rw [view_make, headBytes_eq] at h7
  simp only [Key.Holds, ← secrets_eq hs hS, view_make, layer_K, matrix_eq hs h7, headBytes_eq, encodeT_eq, Binding.make, and_self]

theorem blocks_congr {r n : ℕ} {f f' : ℕ → ℤ} (h : ∀ i < 256 * (r * n), f i = f' i) : Blocks.of r n f = Blocks.of r n f' := by
  funext a; exact Vrf.Lattice.Exec.Vec.of_congr fun i hi => h i (by have := a.isLt; nlinarith)
theorem viewN_readT (pk : Bytes) (i : ℕ) {n : ℕ} (h : n < 256 * (P.layers.getD i (0, 0)).2) :
    viewN (readT P pk i) n = Lattice.readT P pk i n := by
  rw [readT, viewN_split _ _ h, le_eq]; rfl
theorem keyOk_iff (pk : Bytes) : keyOk P pk ↔ KeyOk P pk := by
  simp only [keyOk, KeyOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Array.all_eq_true]
  refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
  have e : (readT P pk i).size = 256 * (P.layers.getD i (0, 0)).2 := size_split ..
  refine forall_congr' fun n => ⟨fun h hn => ?_, fun h hn => ?_⟩
  · rw [← viewN_readT pk i hn, viewN]; have := h (e ▸ hn); have hn := e ▸ hn; simpa [hn] using this
  · have := h (e ▸ hn); rw [← viewN_readT pk i (e ▸ hn), viewN] at this; simpa [hn] using this
theorem readLayer_K (pk : Bytes) (i q : ℕ) {r n n' : ℕ} (A : Mat r n n') (h : (P.layers.getD i (0, 0)).2 = r * n) :
    (readLayer P pk i q A).K = ⟨.of _ _ (Lattice.readT P pk i), A⟩ := by
  simp only [readLayer, make_K]; rw [blocks_congr fun n hn => viewN_readT pk i (h ▸ hn)]
theorem view_readHead (A : Shared P) (pk : Bytes) : (readHead P A pk).view = Head.read P A pk := by
  simp only [readHead, FastHead.view, Head.read]
  rw [readLayer_K, readLayer_K, readLayer_K, readLayer_K, readLayer_K, readLayer_K] <;> rfl
theorem readPublic_eq (hs : Serves P H g) {A pk k} (h : readPublic P H A pk = some k) : k.K.view = Head.read P A pk ∧
    k.K7.K = Binding.read P (g (xofIn P 2 (pk.take (P.offset 6)))) pk ∧ k.pk = pk := by
  simp only [readPublic, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨a7, h7, rfl⟩ := h
  exact ⟨view_readHead .., by rw [readLayer_K _ _ _ _ (by simp [Params.layers]), matrix_eq hs h7]; rfl, rfl⟩
end Vrf.Lattice.Exec
