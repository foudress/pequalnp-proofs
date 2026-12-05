import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142499_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142499_aux

theorem PEqualNP.Outside.L_meta_142499 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (724809124739484175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142499_aux.witness, PEqualNP.Outside.L_meta_142499_aux.basis, by decide, ?_⟩
  decide +kernel
