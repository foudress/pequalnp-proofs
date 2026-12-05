import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [10, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160426_aux

theorem PEqualNP.Outside.L_meta_160426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922126094218300416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_160426_aux.witness, PEqualNP.Outside.L_meta_160426_aux.basis, by decide, ?_⟩
  decide +kernel
