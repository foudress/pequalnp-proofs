import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16594_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16594_aux

theorem PEqualNP.Outside.L_lib_16594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692782571503955502 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16594_aux.witness, PEqualNP.Outside.L_lib_16594_aux.basis, by decide, ?_⟩
  decide +kernel
