import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16572_aux

theorem PEqualNP.Outside.L_lib_16572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14054920759144160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16572_aux.witness, PEqualNP.Outside.L_lib_16572_aux.basis, by decide, ?_⟩
  decide +kernel
