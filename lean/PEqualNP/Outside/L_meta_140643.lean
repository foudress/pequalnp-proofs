import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140643_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140643_aux

theorem PEqualNP.Outside.L_meta_140643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259084372672512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140643_aux.witness, PEqualNP.Outside.L_meta_140643_aux.basis, by decide, ?_⟩
  decide +kernel
