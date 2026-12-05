import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149109_aux

theorem PEqualNP.Outside.L_meta_149109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400837107548160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149109_aux.witness, PEqualNP.Outside.L_meta_149109_aux.basis, by decide, ?_⟩
  decide +kernel
