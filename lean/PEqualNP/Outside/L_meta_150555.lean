import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150555_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150555_aux

theorem PEqualNP.Outside.L_meta_150555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729483953296725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150555_aux.witness, PEqualNP.Outside.L_meta_150555_aux.basis, by decide, ?_⟩
  decide +kernel
