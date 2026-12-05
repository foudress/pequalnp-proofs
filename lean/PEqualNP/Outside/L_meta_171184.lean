import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171184_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171184_aux

theorem PEqualNP.Outside.L_meta_171184 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757320492176900300 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171184_aux.witness, PEqualNP.Outside.L_meta_171184_aux.basis, by decide, ?_⟩
  decide +kernel
