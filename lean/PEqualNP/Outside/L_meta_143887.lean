import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143887_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143887_aux

theorem PEqualNP.Outside.L_meta_143887 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446531872260308736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143887_aux.witness, PEqualNP.Outside.L_meta_143887_aux.basis, by decide, ?_⟩
  decide +kernel
