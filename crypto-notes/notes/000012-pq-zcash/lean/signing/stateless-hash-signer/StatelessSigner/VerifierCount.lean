import StatelessSigner.RandomFunctionLink
import StatelessSigner.RandomFunctionBound
/-! The number of evaluations that Vf makes. -/
namespace HashSigs.Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y)
def nVf : ℕ := 1 + (π.k * (π.a + 1) + 1 + π.L * (π.d + 3) + π.cum π.L)
end HashSigs.Par
