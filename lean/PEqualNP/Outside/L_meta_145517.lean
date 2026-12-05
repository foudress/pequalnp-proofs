import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145517_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145517_aux

theorem PEqualNP.Outside.L_meta_145517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390970623795360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145517_aux.witness, PEqualNP.Outside.L_meta_145517_aux.basis, by decide, ?_⟩
  decide +kernel
