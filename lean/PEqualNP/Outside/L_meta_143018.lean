import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143018_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 4]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143018_aux

theorem PEqualNP.Outside.L_meta_143018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567808163840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143018_aux.witness, PEqualNP.Outside.L_meta_143018_aux.basis, by decide, ?_⟩
  decide +kernel
