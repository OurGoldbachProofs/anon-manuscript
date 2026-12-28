import ErdosHajnalBlockadesAndSixVertexSystems.EhbCFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def extra : List ℕ :=
  [86, 87, 236, 237, 1110, 1111, 1182, 1183, 1214, 1215, 1268, 1269, 1457, 1467, 1468, 1471,
    3308, 3309, 3310, 3451, 3455, 3578, 3948, 3949, 3950, 3966, 7915, 7919]

def tips : List (ℕ × ℕ) :=
  [(86, 18056), (87, 18056), (236, 18056), (237, 18056), (1110, 18056), (1111, 18056), (1182,
    22664), (1183, 22664), (1214, 22664), (1215, 22664), (1268, 21768), (1269, 21768),
    (1457, 21592), (1467, 22728), (1468, 22728), (1471, 22728), (3308, 18056), (3309,
    18056), (3310, 14416), (3451, 22737), (3455, 22737), (3578, 10840), (3948, 22152),
    (3949, 22152), (3950, 14928), (3966, 19024), (7915, 22737), (7919, 22737)]

theorem extra_partition :
    extra.length = 28 ∧ extra.Nodup ∧ tips.map Prod.fst = extra ∧
    (∀ x ∈ extra, x ∈ table6 ∧ x ∉ prime6 ∧ x ∉ fromFour) ∧
    (∀ x ∈ table6, x ∈ fromFour ∨ x ∈ extra ∨ x ∈ prime6) := by
  decide +kernel

theorem tip_check : tips.all (fun t => matchMap 5 6 (factor5 t.1) t.1 t.2) = true := by
  decide +kernel

theorem factor_iff {x : ℕ} (hx : x ∈ extra) :
    HasEH (graph 6 x) ↔ HasEH (graph 5 (factor5 x)) := by
  constructor
  · rw [← extra_partition.2.2.1] at hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e⟩ := map_injection (List.all_eq_true.mp tip_check _ ht)
    exact eh_mono e
  · intro h
    obtain ⟨xt, xnp, _⟩ := extra_partition.2.2.2.1 _ hx
    apply eh_from_factor xt _ (fun _ => h)
    by_contra ne
    exact xnp (prime_representative.mpr ⟨xt, ne⟩)

theorem factor_sizes :
    (extra.filter (fun x => factor5 x == 86)).length = 8 ∧
    (extra.filter (fun x => factor5 x == 237)).length = 8 ∧
    (extra.filter (fun x => factor5 x == 87)).length = 8 ∧
    (extra.filter (fun x => factor5 x == 236)).length = 4 := by
  decide +kernel

end Ehb
