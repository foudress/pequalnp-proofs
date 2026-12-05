import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141355_aux

theorem PEqualNP.Outside.L_meta_141355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657969770496000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141355_aux.witness, PEqualNP.Outside.L_meta_141355_aux.basis, by decide, ?_⟩
  decide +kernel
