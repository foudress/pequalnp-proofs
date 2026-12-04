import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17234_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17234_aux

theorem PEqualNP.Outside.L_lib_17234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107708895972720382 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17234_aux.witness, PEqualNP.Outside.L_lib_17234_aux.basis, by decide, ?_⟩
  decide +kernel
