import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17296_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17296_aux

theorem PEqualNP.Outside.L_lib_17296 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617228604355705544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17296_aux.witness, PEqualNP.Outside.L_lib_17296_aux.basis, by decide, ?_⟩
  decide +kernel
