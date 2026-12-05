import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141003_aux

theorem PEqualNP.Outside.L_meta_141003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (34537999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141003_aux.witness, PEqualNP.Outside.L_meta_141003_aux.basis, by decide, ?_⟩
  decide +kernel
