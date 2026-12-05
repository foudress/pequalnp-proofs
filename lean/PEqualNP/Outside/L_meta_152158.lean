import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152158_aux

theorem PEqualNP.Outside.L_meta_152158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195156190890557440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152158_aux.witness, PEqualNP.Outside.L_meta_152158_aux.basis, by decide, ?_⟩
  decide +kernel
