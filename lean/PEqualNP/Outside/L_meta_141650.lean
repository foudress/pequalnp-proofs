import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141650_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141650_aux

theorem PEqualNP.Outside.L_meta_141650 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395478010974207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141650_aux.witness, PEqualNP.Outside.L_meta_141650_aux.basis, by decide, ?_⟩
  decide +kernel
