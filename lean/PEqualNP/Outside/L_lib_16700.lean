import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16700_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [13, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16700_aux

theorem PEqualNP.Outside.L_lib_16700 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217298316948471876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16700_aux.witness, PEqualNP.Outside.L_lib_16700_aux.basis, by decide, ?_⟩
  decide +kernel
