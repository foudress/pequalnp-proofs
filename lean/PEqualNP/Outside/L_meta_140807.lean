import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140807_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140807_aux

theorem PEqualNP.Outside.L_meta_140807 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384537151231636258 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140807_aux.witness, PEqualNP.Outside.L_meta_140807_aux.basis, by decide, ?_⟩
  decide +kernel
