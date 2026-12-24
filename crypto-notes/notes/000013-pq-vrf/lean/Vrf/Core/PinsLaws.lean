import Vrf.Core.Main
import Vrf.Core.Pins
import Vrf.Core.PinsRing
import Vrf.Core.Statement.PinsLaws
/-! # The laws and the witnesses' claims, read from their theorems -/
namespace Vrf.Core
open Read
variable {Q : Type} {R : Q → Type}
theorem Read.ofWork : Work := ⟨works.1, fun q d c ε a b e f =>
  let h := works.2.1 q d c a b e; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 ε f⟩,
  fun ι s q c ε d h => works.2.2 ι s q c ε d (fun i => (h i).1) (fun i => (h i).2.1) fun i => (h i).2.2⟩
theorem Read.environments : Environments Q R := fun Q' α R' E E' =>
  let t := tables.1 Q R; let s := sides Q Q' α R R' E
  ⟨t.1, t.2.1, t.2.2.1 α, tables.2 Q' α, fun h => ⟨t.2.2.2.1 E h, (t.2.2.2.2 Q' R' E h).1 E', (t.2.2.2.2 Q' R' E h).2⟩,
    fun p => ⟨(s.1 E').1 p, fun m n => (s.2.2.2 m n).1 p⟩, fun p => ⟨(s.1 E').2 p, (s.2.2.1 · p), fun m n => (s.2.2.2 m n).2 p⟩, s.2.1,
    fun s c p b => (means Q R).1 α s c p b E, (means Q R).2, agreeFixed Q α R⟩
theorem Read.circuits : Circuits Q R := fun I J G α β RG o => let p := plays I J Q G α β R RG o
  ⟨noQuery I Q α R o, fun k => ⟨(p.1 · k), (p.2.1 · k)⟩, p.2.2.1, p.2.2.2.1,
    fun A A' j h => ⟨((p.2.2.2.2 A A' h).1 · j), ((p.2.2.2.2 A A' h).2 · j)⟩⟩
theorem Read.games : Games Q R := fun α Y => let k := anyKeyPlayed Q Y R
  ⟨fun S win μ b => let ⟨a, b, c, d, e⟩ := systemPlayed Q α R S win μ b; ⟨a, b, c, fun k => ⟨d k, fun M => ⟨(e M k).2, (e M k).1⟩⟩⟩,
    fun S => let ⟨a, b, c, d, e, f, g⟩ := k.1 S; ⟨b, c, a, d, e, fun l => (f l).1, fun l => (f l).2, g⟩, k.2.1,
    fun S => let ⟨a, b, c, d⟩ := k.2.2 S; ⟨b, a, c, d⟩⟩
theorem Read.secrecy : Secrecy Q R := fun S E μ n =>
  let d := deltaHides Q R S μ; let h := hiddenIsUnpredictable Q R S n; let p := predictsForetells Q R S n
  ⟨realIsChance Q R S E, (d.1 · E), fun b => ⟨(d.2 b).1 E, (d.2 b).2.1, fun A => ((d.2 b).2.2 A).1, fun A => ((d.2 b).2.2 A).2⟩,
    (h.1 μ · E), ⟨h.2.1, fun A => (h.2.2 A).1, fun A => (h.2.2 A).2⟩, p.1 E, p.2.1, fun A => (p.2.2 A).1, fun A => (p.2.2 A).2⟩
theorem Read.rings : Rings Q R := fun S n => let b := blindHides Q R S n
  ⟨fun M μ E => (b.1 M μ E).1, fun M μ y E => (b.1 M μ E).2 y, b.2⟩
theorem Read.aside : Aside Q R := fun Z α V ν E => further Q Z α R V ν E
theorem Read.users : Users Q R := fun S U E => let m := manyUsers Q R S U
  ⟨asked Q R S U E, fun a b => let ⟨c, d, e⟩ := loneUser Q R S U a b; ⟨(c E).1, (c E).2, d, e, e⟩, m.1 E, fun j μ α β f =>
    ⟨((m.2 j).1 α β f).1, ((m.2 j).2 μ).1, fun k w N c => ⟨(((m.2 j).1 α β f).2 k w N · c), (((m.2 j).2 μ).2 k w N · c)⟩⟩⟩
theorem Read.uniqueness : Uniqueness Q R := fun Y E =>
  ⟨fun t => let ⟨a, b, c⟩ := forksAreWrong Q R E t; ⟨a, b, c, fun S l M A => (grades Q Y R S).2.2.2 E l M A t⟩,
    fun S => let ⟨a, b, c⟩ := singleCandidates Q R S E; ⟨a, b, fun M A h => c M h A⟩,
    fun S => let ⟨a, b, c, _⟩ := grades Q Y R S; ⟨a E, b E, c⟩⟩
theorem Read.recoded : Recoded Q R := fun J Y E =>
  ⟨recodeSystem Q R E, fun S v h => let ⟨a, b, c, d, e, f, g⟩ := recodeVerifier Q Y R E S v h
      ⟨a, b, c, d, e, fun m N χ w A μ => ⟨(f m N χ w A).1, (f m N χ w A).2 μ⟩, fun l => (g l).1, fun l => (g l).2⟩,
    recodeScheme Q R E, recodeTag Q R E, fun S g e p v a b c d => let ⟨h, i, j, k⟩ := recodeRing Q R E S g e p v a b c d
      ⟨h, i, j, fun n => (k n).1, fun n => (k n).2⟩, (hashedSystems Q J Y R).1, (hashedSystems Q J Y R).2⟩
theorem lawsRead : AllLaws := ⟨ofWork, fun _ _ => ⟨environments, circuits, games, secrecy, rings, Read.aside, users, uniqueness, recoded⟩⟩
theorem witnessesRead : Witnesses := by
  refine ⟨fun N K C X M Y _ _ _ _ _ _ _ => ⟨?_, ?_⟩, ?_, tableMeets.2.2, ledgerMeets.2.2⟩
  rotate_right
  · obtain ⟨a, b, c, d, _⟩ := ledgerMeets.2.1
    refine ⟨tableMeets.2.1.1.le, tableMeets.2.1.2.2, a.le, b, c.le, d, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    rw [work, Real.sqrt_mul_self (by positivity), show (2 : ℝ) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Real.sqrt_mul_self (by positivity),
      Fintype.card_fin]
    norm_num
  · obtain ⟨⟨a, b, c, d, e, f, g⟩, ⟨h, i, j⟩, k, ⟨l, m⟩, n⟩ := tableMeets.1 N K C Y
    exact ⟨a, fun U => ⟨b U, fun A => (c U A).1,
      fun A => (c U fun k => (fun g => (g.1, g.2.1, ())) <$> A k).2 A⟩, fun A => ⟨d A, f A⟩, fun A => ⟨e A, g A⟩,
      h, i, j, Table.sim N K C Y, l, fun q => ⟨(k q).1, (k q).2, (m q).1, (m q).2⟩, fun q d h => ⟨(n q d h).1, (n q d h).2.1,
        (n q d h).2.2.1, tableRare.2 N K C Y q d h, tableRare.1 N K C Y q d h, (n q d h).2.2.2⟩⟩
  · obtain ⟨⟨a, b, c⟩, d, e⟩ := ledgerMeets.1 K C X M Y
    exact ⟨fun A => ⟨a A, b A⟩, c, fun n => ⟨fun b => (d n b).1, fun b q => ((d n b).2 q).1, fun b q => ((d n b).2 q).2, _, e n⟩⟩
end Vrf.Core
