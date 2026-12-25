import CondensedDeepExt.HomLocal

noncomputable section
namespace CondensedDeepExt

theorem local_scalable {p : ℕ} (hp : Nat.Prime p) : Scalable (LocalField p) :=
  fun _ hn => point_scalar_of_iso (local_scalar_iso hp hn)
end CondensedDeepExt
