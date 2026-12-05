import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145750_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145750_aux

theorem PEqualNP.Outside.L_meta_145750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553090633472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145750_aux.witness, PEqualNP.Outside.L_meta_145750_aux.basis, by decide, ?_⟩
  decide +kernel
