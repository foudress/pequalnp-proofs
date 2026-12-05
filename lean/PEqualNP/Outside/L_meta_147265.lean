import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147265_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147265_aux

theorem PEqualNP.Outside.L_meta_147265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868346990873595084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_147265_aux.witness, PEqualNP.Outside.L_meta_147265_aux.basis, by decide, ?_⟩
  decide +kernel
