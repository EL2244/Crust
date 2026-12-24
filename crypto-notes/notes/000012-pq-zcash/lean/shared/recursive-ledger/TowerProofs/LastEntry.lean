import TowerProofs.OneProofDesignTheorem
/-! The forger's list is finite: when only reads and ignored messages follow the last coin, one log entry fixes statement, tables and output. -/
open Finset Classical
namespace TowerProofs
namespace IOP
variable {Msg Cell S α : Type}
/-- only reads remain; messages are ignored -/
def Quiet : IOP Msg Cell S α → Prop
  | ret _ | rej => True
  | send _ k => (∀ m m', k m = k m') ∧ ∀ m, Quiet (k m)
  | read _ _ k => ∀ s, Quiet (k s)
  | _ => False
def Ends : IOP Msg Cell S α → Prop
  | ret _ => False
  | rej => True
  | send _ k => ∀ m, Ends (k m)
  | commit _ k => Ends k
  | coin _ k => ∀ c, Ends (k c) ∨ Quiet (k c)
  | read _ _ k => ∀ s, Ends (k s)
end IOP
namespace Fmt
variable {In Out X Msg S α : Type} {σ : Sig In Out} {F : Fmt σ X Msg S} {B : Log In Out} (hc : ¬ σ.Col B) {x : X} {p : IOP Msg Out S α}
include hc
theorem Acc.quiet {pre suf a} (h : F.Acc B x p pre suf a) (q : p.Quiet) : ∀ pre' suf' a', roots pre' = roots pre → F.Acc B x p pre' suf' a' → a' = a ∧ roots suf' = [] := by
  induction h with
  | ret => intro _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
  | send _ ih => intro _ _ _ e h; cases h with | send h => have := fun z => ih (q.2 _) _ _ _ z (q.1 _ _ ▸ h); exact this (by simp [roots_append, roots, e])
  | commit | coin => cases q
  | read m o _ ih => intro _ _ _ e h; cases h with | read m' o' h => cases (e ▸ m').symm.trans m; cases F.opens_uniq hc o o'; exact ih (q _) _ _ _ e h
theorem Acc.ends {pre suf a} (h : F.Acc B x p pre suf a) (q : p.Ends) : ∃ s y t z, suf = s ++ .coin y :: t ∧ F.Chain B x (pre ++ s) z ∧ B (z, y) ∧
    ∀ t' a', F.Acc B x p pre (s ++ .coin y :: t') a' → a' = a ∧ roots t' = [] := by
  induction h with
  | ret => cases q
  | send _ ih => obtain ⟨s, y, t, z, rfl, c, b, u⟩ := ih (q _); exact ⟨_ :: s, y, t, z, rfl, by simpa using c, b, fun _ _ h => by cases h with | send h => exact u _ _ h⟩
  | commit _ ih => obtain ⟨s, y, t, z, rfl, c, b, u⟩ := ih q; exact ⟨_ :: s, y, t, z, rfl, by simpa using c, b, fun _ _ h => by cases h with | commit h => exact u _ _ h⟩
  | coin c b h ih =>
    rcases q _ with q | q
    · obtain ⟨s, y, t, z, rfl, c, b, u⟩ := ih q; exact ⟨_ :: s, y, t, z, rfl, by simpa using c, b, fun _ _ h => by cases h with | coin _ _ h => exact u _ _ h⟩
    · exact ⟨[], _, _, _, rfl, by simpa using c, b, fun _ _ g => by cases g with | coin _ _ g => exact h.quiet hc q _ _ _ rfl g⟩
  | read m o _ ih =>
    obtain ⟨s, y, t, z, e, c, b, u⟩ := ih (q _)
    exact ⟨s, y, t, z, e, c, b, fun _ _ h => by cases h with | read m' o' h => cases m'.symm.trans m; cases F.opens_uniq hc o o'; exact u _ _ h⟩
/-- at most one (statement, tables, output) for each entry of the log -/
theorem by_entry {ver : X → IOP Msg Out S α} (q : ∀ x, (ver x).Ends) : ∃ γ : In × Out → Option (X × List (Tab S) × α),
    ∀ x tr a, F.Acc B x (ver x) [] tr a → ∃ e, B e ∧ γ e = some (x, F.tabs B x tr, a) := by
  refine ⟨fun e => pick fun r => ∃ s t, F.Chain B r.1 s e.1 ∧ F.Acc B r.1 (ver r.1) [] (s ++ .coin e.2 :: t) r.2.2 ∧ r.2.1 = F.tabs B r.1 s, fun x tr a h => ?_⟩
  obtain ⟨s, y, t, z, rfl, c, b, u⟩ := h.ends hc (q x)
  have e : F.tabs B x (s ++ .coin y :: t) = F.tabs B x s := by simp [tabs, roots_append, roots, (u _ _ h).2]
  refine ⟨(z, y), b, pick_eq ⟨s, t, c, h, e⟩ ?_⟩
  rintro ⟨x', _, a'⟩ ⟨s', t', c', h', k⟩
  simp only at k c' h'; subst k
  obtain ⟨rfl, rfl⟩ := F.chain_uniq hc c c'
  cases (u _ _ h').1; exact e ▸ rfl
end Fmt
open TowerField Rows
/-- no message at all after the last coin -/
def IOP.Mute {Msg Cell S α : Type} : IOP Msg Cell S α → Prop
  | .ret _ | .rej => True
  | .read _ _ k => ∀ s, Mute (k s)
  | _ => False
def IOP.EndsM {Msg Cell S α : Type} : IOP Msg Cell S α → Prop
  | .ret _ => False
  | .rej => True
  | .send _ k => ∀ m, EndsM (k m)
  | .commit _ k => EndsM k
  | .coin _ k => ∀ c, EndsM (k c) ∨ Mute (k c)
  | .read _ _ k => ∀ s, EndsM (k s)
theorem BlakeCipher.NF.ver_ends {π n0} {α : Type} (N : BlakeCipher.NF π n0) {p : N.X → IOP (List K) (BlakeCipher.NF.Cell0 n0) (List K) α} {f} (h : (p f).EndsM) : (N.ver p f).Ends := by
  have mu : ∀ q : IOP (List K) (BlakeCipher.NF.Cell0 n0) (List K) α, q.Mute → ∀ rd b, (∀ b', N.norm f q rd b = N.norm f q rd b') ∧ (N.norm f q rd b).Quiet := fun q h rd b => by
    induction q with
    | ret | rej => exact ⟨fun _ => rfl, trivial⟩
    | read l i k ih => exact ⟨fun b' => congrArg (IOP.read l i) (funext fun s => (ih s (h s)).1 b'), fun s => (ih s (h s)).2⟩
    | _ => cases h
  intro hs; beta_reduce
  generalize p f = q, 0 = rd, List.flatMap D.l hs = b at h
  induction q generalizing rd b with
  | ret | rej => exact h
  | send _ _ ih => exact ih _ _ _ (h _)
  | commit _ _ ih => exact ih _ _ h
  | coin _ k ih => exact fun c => (h _).imp (fun e _ => ih _ _ _ e) fun e => ⟨fun _ _ => (mu _ e _ _).1 _, fun _ => (mu _ e _ _).2⟩
  | read _ _ _ ih => exact fun s => ih _ _ _ (h s)
theorem FamilyFormats.up_ends {κ} {α : Type} {p : IOP FamilyFormats.St (FamilyFormats.Cell0 κ) (List K) α} (h : p.EndsM) : (FamilyFormats.up p).Ends := by
  have mu : ∀ q : IOP FamilyFormats.St (FamilyFormats.Cell0 κ) (List K) α, q.Mute → (FamilyFormats.up q).Quiet := fun q h => by
    induction q with
    | ret | rej => trivial
    | read l i k ih => exact fun s => ih s (h s)
    | _ => cases h
  induction p with
  | ret | rej => exact h
  | send _ _ ih => exact fun _ => ih _ (h _)
  | commit _ _ ih => exact ih h
  | coin _ k ih => exact fun c => (h _).imp (ih _) (mu _)
  | read _ _ _ ih => exact fun s => ih _ (h s)
/-- the list has at most n gates for each entry of the log -/
theorem BlakeCipher.Build.listed_le {π κ n0 Cert} {b0 : BlakeCipher.Build π n0 Cert} {l : BlakeCipher.KL κ (BlakeCipher.Gt Cert)} {kg D} {n : ℕ} (e1 : ∀ f, (b0.p f).EndsM) (e2 : ∀ f, (l.p f).EndsM)
    (n1 : ∀ f w, (b0.gates f w).length + (kg f w).length ≤ n) (n2 : ∀ f w, (l.gates f w).length ≤ n) (c1 : ¬ (BlakeCipher.sig π).Col (· ∈ D.toLeft)) (c2 : ¬ (FamilyFormats.sig κ).Col (· ∈ D.toRight)) :
    ∃ L : Build.En2 π κ → List _, (∀ e, (L e).length ≤ n) ∧ ∀ g, Listed b0 l kg D g → ∃ e ∈ D, g ∈ L e := by
  obtain ⟨γ, h⟩ := Fmt.by_entry (F := b0.N.fmt) c1 fun f => b0.N.ver_ends (e1 f)
  obtain ⟨δ, k⟩ := Fmt.by_entry (F := l.N.fmt) c2 fun f => FamilyFormats.up_ends (e2 f)
  refine ⟨Sum.elim (fun e => (γ e).elim [] fun r => (b0.gates r.1 (b0.E r.1 r.2.1 r.2.2)).map (.map .inl id) ++ (kg r.1 (b0.E r.1 r.2.1 r.2.2)).map (.map .inr id))
    fun e => (δ e).elim [] fun r => (l.gates r.1 (l.E r.1 r.2.1 r.2.2)).map (.map .inl id), ?_, ?_⟩
  · rintro (e | e)
    · simp only [Sum.elim_inl]; cases γ e <;> simp [n1]
    · simp only [Sum.elim_inr]; cases δ e <;> simp [n2]
  · rintro g (⟨f, tr, a, u, -, v⟩ | ⟨f, tr, a, u, -, v⟩)
    · obtain ⟨e, m, x⟩ := h f tr a u; exact ⟨.inl e, mem_toLeft.mp m, by simp only [Sum.elim_inl, x]; exact List.mem_append.mpr v⟩
    · obtain ⟨e, m, x⟩ := k f tr a u; exact ⟨.inr e, mem_toRight.mp m, by simp only [Sum.elim_inr, x]; exact v⟩
#print axioms BlakeCipher.Build.listed_le
end TowerProofs
