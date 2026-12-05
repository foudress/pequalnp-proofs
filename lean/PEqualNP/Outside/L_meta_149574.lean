import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149574_aux

theorem PEqualNP.Outside.L_meta_149574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1220494122816647408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149574_aux.witness, PEqualNP.Outside.L_meta_149574_aux.basis, by decide, ?_⟩
  decide +kernel
