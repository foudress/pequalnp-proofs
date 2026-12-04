import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16408_aux

theorem PEqualNP.Outside.L_lib_16408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (792328905254957296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16408_aux.witness, PEqualNP.Outside.L_lib_16408_aux.basis, by decide, ?_⟩
  decide +kernel
