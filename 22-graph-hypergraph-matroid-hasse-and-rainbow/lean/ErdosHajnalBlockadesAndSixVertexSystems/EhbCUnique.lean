import ErdosHajnalBlockadesAndSixVertexSystems.EhbCMoment
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCExhaust
import Mathlib.Data.List.Nodup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem signature_distinct : (table6.map (moment 6)).Nodup := by
  decide +kernel

theorem only_once {x y : ℕ} (a : x ∈ table6) (b : y ∈ table6)
    (h : Same (graph 6 x) (graph 6 y)) : x = y :=
  List.inj_on_of_nodup_map signature_distinct a b (iso_moment h)

theorem table6_distinct : table6.Nodup := List.Nodup.of_map _ signature_distinct

theorem order_six_classes : table6.length = 156 ∧ table6.Nodup ∧
    ∀ G : SimpleGraph (Fin 6), ∃! x, x ∈ table6 ∧ Same (graph 6 x) G := by
  refine ⟨rfl, table6_distinct, fun G => ?_⟩
  obtain ⟨x, a, ⟨e⟩⟩ := cover6 G
  refine ⟨x, ⟨a, ⟨e⟩⟩, ?_⟩
  rintro y ⟨b, ⟨f⟩⟩
  exact only_once b a ⟨f.trans e.symm⟩

end Ehb
