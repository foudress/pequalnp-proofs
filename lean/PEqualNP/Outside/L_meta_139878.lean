import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139878_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139878_aux

theorem PEqualNP.Outside.L_meta_139878 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18052942993308577792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139878_aux.witness, PEqualNP.Outside.L_meta_139878_aux.basis, by decide, ?_⟩
  decide +kernel
