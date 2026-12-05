import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150464_aux

theorem PEqualNP.Outside.L_meta_150464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216135478966484992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150464_aux.witness, PEqualNP.Outside.L_meta_150464_aux.basis, by decide, ?_⟩
  decide +kernel
