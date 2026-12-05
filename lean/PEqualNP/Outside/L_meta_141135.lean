import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141135_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [5, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141135_aux

theorem PEqualNP.Outside.L_meta_141135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542121117908992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141135_aux.witness, PEqualNP.Outside.L_meta_141135_aux.basis, by decide, ?_⟩
  decide +kernel
