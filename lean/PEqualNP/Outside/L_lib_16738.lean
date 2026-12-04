import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16738_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16738_aux

theorem PEqualNP.Outside.L_lib_16738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692951690955192460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16738_aux.witness, PEqualNP.Outside.L_lib_16738_aux.basis, by decide, ?_⟩
  decide +kernel
