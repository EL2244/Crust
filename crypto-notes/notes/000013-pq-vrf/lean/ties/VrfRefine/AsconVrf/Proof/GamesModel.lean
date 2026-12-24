import Vrf.Symmetric.AnyKey.Proof.OnBytes
import Vrf.Vole.AesHide.Proof.Counts
/-! # At fixed tables the model's evaluation, prover and verifier return one value -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded Vrf.Symmetric.AsconVrf
open Common hiding beside right
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

/-- The program returns one value at each table. -/
def Sure (p : Prog Q R α) : Prop := ∀ g, fixed g p = .pure (val g p)
theorem Sure.plain {p : Prog Q R α} (h : NoDraw p) : Sure p := fun g => fixed_eq_val g h
theorem Sure.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Sure p) (k : ∀ a, Sure (f a)) : Sure (p >>= f) := fun g => by
  rw [Vole.fixed_bind, h, PMF.pure_bind, k, val_bind]
theorem Sure.map {p : Prog Q R α} (h : Sure p) (f : α → β) : Sure (f <$> p) := h.bind fun _ => .plain trivial
theorem Sure.via {p : Prog Q R α} (h : Sure p) {k : (x : Q) → Prog Q' R' (R x)} (n : ∀ x, NoDraw (k x)) : Sure (p.via k) := fun g => by
  rw [Math.fixed_via g k _ (fun x => fixed_eq_val g (n x)), h, val_via]
theorem Sure.sample (a : α) : Sure (Common.sample (PMF.pure a) : Prog Q R α) := fun g => by
  have := val_mem_fixed g (Common.sample (PMF.pure a) : Prog Q R α)
  rw [Vrf.Math.fixed_sample] at this ⊢
  rw [(PMF.mem_support_pure_iff ..).1 this]
/-- Evaluation, the prover and the verifier return one value, and the prover keeps the key. -/
def Steady (S : Scheme Q R) : Prop := (∀ pk k x, Sure (S.eval pk k x)) ∧
  (∀ pk k x a, Sure (S.prove pk k x a) ∧ ∀ g, (val g (S.prove pk k x a)).2 = k) ∧ ∀ pk x π, Sure (S.verify pk x π)
theorem Steady.fails {S : Scheme Q R} (h : Steady S) (b pk k x a) : Sure (S.fails b pk k x a) :=
  (h.1 _ _ _).bind fun _ => (h.2.1 _ _ _ _).1.bind fun r => by cases r.1.1; exacts [.plain trivial, (h.2.2 _ _ _).map _]
theorem frame_steady {G Z W K P Y : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel} (Γ : Nizk.System rel V P K)
    (hv : ∀ s π, NoDraw (Γ.verify s π)) (hp : ∀ s w, Sure (Γ.prove s w)) : Steady (F.scheme Γ Y) := by
  have o {v : Nizk.World RG V (Option F.Val)} (h : NoDraw v) (j : F.PK × F.In) : NoDraw (outer Y (pure j) v) :=
    noDraw_bind (noDraw_left h) fun | none => trivial | some _ => fun _ => trivial
  refine ⟨fun pk k x => .plain (o (noDraw_map _ (F.noDraw_value ..)) _), fun pk k x _ => ⟨Sure.via ?_ fun _ _ => trivial, fun g => ?_⟩,
    fun pk x π => .plain (o (F.noDraw_verify hv ..) _)⟩
  · exact (Sure.plain (F.noDraw_value ..)).bind fun _ => (Sure.plain (F.noDraw_stmt ..)).bind fun _ =>
      (Sure.plain (noDraw_left (F.plain.2.2.2 ..))).bind fun _ => Sure.bind (p := Nizk.own _) (Sure.via (hp _ _) (by exact fun _ _ => trivial)) fun _ => .plain trivial
  · simp only [Core.left, val_bind, val_via, val_pure]
theorem ops_sure {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z V} {O : Ops R Z V} {short} (hT : O.T.Correct short) (hO : O.Plain)
    (h1 : NoDraw O.nonce) (h3 : ∀ s σ w, NoDraw (O.coins s σ w)) (a F once t s w) : Sure ((O.system F (.fixed R a) once t).prove s w) :=
  (Sure.sample _).bind fun _ => .plain (Cipher.noDraw_prove_of _ _ _ h1 hO.2 h3 hT.grow hO.3 hO.4
    hO.1.first hO.1.one hO.1.second (Cipher.noDraw_rounds _ hO.1.ask hO.1.next) hO.1.chi hO.1.third hO.1.last hT.reveal)
theorem coins_plain (P : Cipher.Params) (s σ w) : NoDraw ((Cipher.ops P).coins s σ w) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_all fun _ => noDraw_call _) fun _ =>
    noDraw_bind (noDraw_all fun _ => noDraw_call _) fun _ => noDraw_pure _
theorem system_sure (P : Cipher.Params) (nm n) :
    (∀ t π, NoDraw ((aesSystem P nm n).verify t π)) ∧ ∀ t w, Sure ((aesSystem P nm n).prove t w) := by
  have hO := plain_naming (Cipher.ops_plain (P := P)) nm
  refine ⟨fun t π => (congrArg NoDraw (if_pos trivial : (aesSystem P nm n).verify t π = _)).mpr
    (Ops.noDraw_verify (O := naming (R := P.R) (Cipher.ops P) nm) Cipher.ops_correct hO _ _), fun t w => ?_⟩
  exact ops_sure (O := naming (R := P.R) (Cipher.ops P) nm) Cipher.ops_correct hO (noDraw_pure _) (fun s => coins_plain P (nm s)) _ _ _ _ t w
theorem Steady.written {S : Scheme Q R} (h : Steady S) (C : Writing S R') (n : ∀ z, NoDraw (C.layer z)) : Steady C.scheme := by
  refine ⟨fun pk k x => ((h.1 _ _ _).via n).map _, fun pk k x a => ⟨((h.2.1 _ _ _ _).1.via n).map _, fun g => ?_⟩, fun pk x π => ?_⟩
  · simp only [val_map, val_via, Prod.map_snd, id, (h.2.1 ..).2]
  · show Sure ((C.decode π).elim _ _)
    cases C.decode π with
    | none => exact .plain trivial
    | some d => exact ((h.2.2 _ _ _).via n).map _
theorem model_steady (s : Size) {In : Type} (bytes : In → Bytes) : Steady (scheme s bytes) :=
  have h := system_sure (P s In) Stmt.name 0
  (frame_steady (Y := Cipher.Dg) (aesFrame In (P s In)) _ h.1 h.2).written (writing s bytes) (layer_plain s)
end VrfRefine.AsconVrf
