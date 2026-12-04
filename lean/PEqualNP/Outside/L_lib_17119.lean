import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17119_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17119_aux

theorem PEqualNP.Outside.L_lib_17119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867185945615593028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17119_aux.witness, PEqualNP.Outside.L_lib_17119_aux.basis, by decide, ?_⟩
  decide +kernel
