import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17139_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17139_aux

theorem PEqualNP.Outside.L_lib_17139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196896790200172672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17139_aux.witness, PEqualNP.Outside.L_lib_17139_aux.basis, by decide, ?_⟩
  decide +kernel
