import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17184_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17184_aux

theorem PEqualNP.Outside.L_lib_17184 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982387748460337402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17184_aux.witness, PEqualNP.Outside.L_lib_17184_aux.basis, by decide, ?_⟩
  decide +kernel
