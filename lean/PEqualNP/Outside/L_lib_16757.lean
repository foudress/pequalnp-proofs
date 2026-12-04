import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16757_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16757_aux

theorem PEqualNP.Outside.L_lib_16757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659534580558115744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16757_aux.witness, PEqualNP.Outside.L_lib_16757_aux.basis, by decide, ?_⟩
  decide +kernel
