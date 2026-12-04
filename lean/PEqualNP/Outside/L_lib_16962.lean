import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16962_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16962_aux

theorem PEqualNP.Outside.L_lib_16962 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14180958550615900160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16962_aux.witness, PEqualNP.Outside.L_lib_16962_aux.basis, by decide, ?_⟩
  decide +kernel
