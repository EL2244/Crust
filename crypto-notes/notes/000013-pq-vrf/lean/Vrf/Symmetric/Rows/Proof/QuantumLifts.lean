import Vrf.Symmetric.Rows.Statement.QuantumLifts
import Vrf.Symmetric.Rows.Proof.QuantumSum
import Vrf.Vole.QuantumHide.Main
import Vrf.Symmetric.Quantum.Witness.Controls
import Vrf.Symmetric.Quantum.Proof.Named
/-! # Lifts for the AES-sum row -/
noncomputable section
namespace Vrf.Symmetric.Rows.QFig
open Classical Vrf.Core Vole Qrom
open Common hiding beside right
open _root_.Quantum (Code Tabled)
section
open Common.Prog
variable {Q Q' α β : Type} {A : Q → Type} {A' : Q' → Type}
/-- Code around a played program, which spends r calls at first and w for each message. -/
theorem played_code {I J : Type} [Nonempty β] [∀ x, Nonempty (A x)] (c : Code I A α J A' β) {p : I → Prog Q A α} {a o a' o' j q d h k r w n}
    (hp : Played a o j q d h p) (hn : Sends a p n) (oracle : ∀ x s, a x → ∃ f, Reads a' o' f (if o x then k else 0) ∧ c.host x s = (·, s) <$> f)
    (first : ∀ y, Law.Calls o' (c.first y) r) (msg : ∀ x s, ¬ a x → Law.Calls o' (c.host x s) w) (last : ∀ b s, Law.Calls o' (c.last b s) 0) :
    Played a' o' (j * k) q d (r + w * n + k * h) (c.run p) :=
  Qrom.playing.2.1 _ _ _ _ _ _ A A' p c a o a' o' j q d h k r (w * n) 0 hp oracle
    (fun y => Law.spends_of_calls (first y) le_rfl fun _ _ _ => own_of_calls msg (hn _) _) last
/-- Fewer calls may count. -/
theorem played_fewer {I : Type} [Nonempty α] [∀ x, Nonempty (A x)] {p : I → Prog Q A α} {a o o' : Q → Bool} {j q d h n} (hp : Played a o j q d h p)
    (hn : Sends a p n) (e : ∀ x, o' x → o x ∧ a x) : Played a o' j q d h p := by
  have := played_code ⟨Unit, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun b _ => pure b⟩ (a' := a) (o' := o') (k := 1) (r := 0) (w := 0) hp hn
    (fun x _ hx => ⟨call x, ⟨hx, by cases u : o' x; exacts [Nat.zero_le _, by simp [(e x u).1]], fun _ => trivial⟩, rfl⟩) (fun _ => trivial)
    (fun x _ hx => ⟨by cases u : o' x; exacts [le_rfl, (hx (e x u).2).elim], fun _ => trivial⟩) fun _ _ => trivial
  simp only [mul_one, one_mul, zero_mul, zero_add] at this
  refine ((Qrom.playing.1 ..).2.2.2.2 _ this).2.1 _ id _ fun i => .of_eq ?_
  simp only [Code.run, id, pure_bind, serve_still, bind_map_left, bind_pure, via_self]
end
variable {G Z M I α : Type} {RG : G → Type} {V : Z → Type} {RM : M → Type}
theorem played_apart [∀ g, Finite (RG g)] [Nonempty α] [∀ x, Nonempty (Two (Two RG V) RM x)] (ν : (z : Z) → PMF (V z)) {a o : (G ⊕ Z) ⊕ M → Bool}
    {a' o' : G ⊕ M → Bool} (fin : ∀ m, a' (.inr m) → Finite (RM m)) (ha : ∀ g, a' (.inl g)) (hm : ∀ m, a (.inr m) → a' (.inr m)) (hl : ∀ c, a (.inl c))
    (h₁ : ∀ g, o' (.inl g) → o (.inl (.inl g))) (h₂ : ∀ m, o' (.inr m) → o (.inr m) ∧ a (.inr m)) {p : I → Prog _ (Two (Two RG V) RM) α} {q d h n}
    (c : Played a o 1 q d h p) (hn : Sends a p n) : Played a' o' 1 q d h fun i => apart ν (p i) := by
  have t {x y : Bool} (i : x → y) : x.toNat ≤ if y then 1 else 0 := by cases x <;> simp_all
  refine (playing.2.2.1 I _ _ _ _ _ ν a' o' 1 q d h (.inr fun | .inl _, _ => inferInstance | .inr m, u => fin m u)).1 _ ?_
  have := played_code ⟨Unit, fun i => pure (i, ()), fun x s => (·, s) <$> shift x, fun b _ => pure b⟩ (a' := Sum.elim a' all)
    (o' := Sum.elim o' fun _ => false) (k := 1) (r := 0) (w := 0) c hn ?_ (fun _ => trivial) ?_ fun _ _ => trivial
  · simp only [mul_one, one_mul, zero_mul, zero_add] at this
    refine ((Qrom.playing.1 ..).2.2.2.2 _ this).2.1 _ id _ fun i => .of_eq ?_
    simp only [Code.run, id, pure_bind, serve_still, bind_map_left, bind_pure]
  · rintro ((x | x) | x) s hx
    exacts [⟨_, by exact ⟨ha x, t (h₁ x), fun _ => trivial⟩, rfl⟩, ⟨_, by exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl⟩,
      ⟨_, by exact ⟨hm x hx, t fun u => (h₂ x u).1, fun _ => trivial⟩, rfl⟩]
  · rintro (x | x) s hx
    · exact (hx (hl x)).elim
    · exact ⟨by
        show (o' (.inr x)).toNat ≤ 0
        cases u : o' (.inr x); exacts [le_rfl, (hx (h₂ x u).2).elim], fun _ => trivial⟩
theorem sumLifts : SumLifts := by
  intro In Γ c z co sa H dg n₀ R C D Y μ A q l h n hA s S B
  let L := R.form Γ C 15 c z co sa
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have n₁ : ∀ c, Nonempty (Two (Normal.Hash (Two (Aes.SumHash In) (Pt.Ans (R := C.rel) (X := L.X))) ((R.PK × R.In) × R.Val) Y) (D.outputs Y).Reply c) := by
    rintro (((c | c) | c) | e | (_ | _) | p)
    exacts [inferInstance, inferInstance, ⟨μ.support_nonempty.some⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
  have n₂ : ∀ c, Nonempty (Two (Two (Aes.SumHash In) (Pt.Ans (R := C.rel) (X := L.X))) D.values.Reply c) := by
    rintro ((c | c) | e | (_ | _) | p)
    exacts [inferInstance, inferInstance, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
  have n₃ : ∀ c, Nonempty (Two (Two (Aes.SumHash In) (Pt.Ans (R := C.rel) (X := L.X))) D.F.keyed.tested.Reply c) := by
    rintro ((c | c) | e | a | p)
    exacts [inferInstance, inferInstance, ⟨none⟩, a.elim, ⟨none⟩]
  have n₄ : ∀ c, Nonempty (Two S.Ans S.keyed.tested.Reply c) := by
    rintro ((c | c) | e | a | p)
    exacts [inferInstance, inferInstance, ⟨none⟩, a.elim, ⟨none⟩]
  let B₀ : D.values.Player Prop := (Normal.toValues id Normal.named μ).run A
  have s₀ : Sends Sum.isLeft B₀ n := (holder_counts D.Γ D.gen D.key D.prove μ A n s).1
  have p₀ (o) (ho : ∀ m, o (.inr m) = false) : Played Sum.isLeft o 1 q l h B₀ := by
    have := (holder_lift D.Γ D.gen D.key D.prove μ ho).played
      (played_fewer hA s (by rintro ((_ | _) | _) u <;> first | exact ⟨rfl, rfl⟩ | cases u)) s
    refine (playing.2.2.1 _ _ _ _ _ _ _ _ _ 1 q l h (.inr ?_)).1 _ (by simp only [zero_mul, zero_add] at this; exact this)
    rintro ((c | c) | c) u
    exacts [inferInstance, inferInstance, nomatch u]
  have ask (pk) : Law.Calls asks (D.teller.run B₀ pk) n := by
    refine Law.calls_mono (Hop.calls_add (teller_first D (m := fun _ => false) (fun _ => rfl) pk (calls_none _ fun _ => rfl)).1 fun y =>
      Hop.calls_add (m := 0) (Nizk.calls_serve_one (k := 1) (fun x s => ?_) (s₀ _) _) fun _ => trivial) (by omega)
    rcases x with c | x
    · refine Law.calls_map.2 ?_
      rcases c with g | z
      exacts [⟨le_rfl, fun _ => trivial⟩, (D.reads_query (a := D.F.keyed.tested.mark) (m := fun _ => false) (u := 0) (v := 0) (fun _ => teller_up D _ le_rfl)
        (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => teller_up D _ le_rfl) (fun _ _ => calls_none _ fun _ => rfl) _ z).calls]
    · exact teller_msg D (m := fun _ => false) (u := 1) (w := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
        (fun _ _ _ _ => calls_none _ fun _ => rfl) _ s nofun
  have s₁ : Sends D.F.keyed.tested.mark (D.teller.run B₀) n := fun pk => by
    convert ask pk using 2; rename_i c; rcases c with c | c | c | c <;> first | rfl | exact c.elim | (cases c <;> rfl)
  have s₂ : Sends S.keyed.tested.mark B n := fun pk => Law.calls_map.2 (Normal.calls_keeps _ (Nizk.calls_via_one (by
    rintro ((x | x) | x | x | x) <;> first | exact x.elim | exact ⟨by cases x <;> exact le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => trivial⟩) (ask pk)) _)
  have fin : ∀ m, S.keyed.tested.mark (.inr m) → Finite (S.keyed.tested.Reply m) := fun
    | .output _, _ | .peek _, _ => inferInstanceAs (Finite (Option Blk)) | .act a, _ => a.elim
  have t := (teller_tests D).played (p₀ onZ fun _ => rfl) s₀
  have u := (teller_hashes D (o := all) (r := 1) (w := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ => trivial)).played (p₀ (onG all) fun _ => rfl) s₀
  simp only [zero_mul, zero_add, add_zero] at t
  refine ⟨played_apart _ fin (fun _ => rfl) (by rintro (_ | _ | _) u <;> exact u) (fun _ => rfl) (by rintro _ u; cases u)
    (by rintro (_ | _ | _) u <;> first | exact ⟨u, u⟩ | cases u) t s₁, ?_⟩
  have b : Played S.keyed.tested.mark Sum.isLeft 1 q l _ B := played_apart _ fin (fun _ => rfl) (by rintro (_ | _ | _) u <;> exact u) (fun _ => rfl)
    (fun _ _ => rfl) (by rintro _ u; cases u) u s₁
  refine ((Qrom.playing.1 ..).2.2.2.2 _ (played_code S.prober (k := 1) (r := 1) (w := 1) b s₂ ?_
    (fun _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) ?_ fun _ _ => trivial)).2.2 _ _ _ _ le_rfl le_rfl le_rfl (by omega)
  · rintro (x | x | a | g) s hx
    exacts [⟨S.up x, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, (nomatch hx), a.elim, ⟨_, by exact trivial, rfl⟩]
  · rintro (x | x | a | g) s hx
    exacts [(hx rfl).elim, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, a.elim, (hx rfl).elim]
end Vrf.Symmetric.Rows.QFig
