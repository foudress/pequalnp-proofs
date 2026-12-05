import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156036_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156036_aux

theorem PEqualNP.Outside.L_meta_156036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16348629601114783744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156036_aux.witness, PEqualNP.Outside.L_meta_156036_aux.basis, by decide, ?_⟩
  decide +kernel
