import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The seven-term ternary certificate

Only the table is supplied. All comparisons are evaluated by conversion on
natural numbers. The last section interprets them as inequalities over ℝ.
-/

namespace SevenTerms

/-! ## Data

Indices increase with bias. The stored coordinate is 25 + s, so that both
entries of the likelihood pair are natural numbers.
-/

private def push {α : Type} (x : α) (xs : ℕ → α) (i : ℕ) : α :=
  Nat.casesOn i x xs

local infixr:65 " ▹ " => push

def plus : ℕ → ℕ :=
  0 ▹ 15 ▹ 16 ▹ 21 ▹ 22 ▹ 23 ▹ 24 ▹ 25 ▹ 26 ▹ 27 ▹ 28 ▹ 29 ▹ 34 ▹ 35 ▹ 50 ▹ (fun _ => 0)

def minus (i : ℕ) : ℕ := 50 - plus i

def offset : ℕ := 100000000000000000000

-- Lexicographic order on 0 ≤ i ≤ j ≤ k < 15. Plane i, row j - i,
-- column k - j stores the signed entry plus offset. Padding is zero.
private def pad : ℕ → ℕ := fun _ => 0

private def plane0 : ℕ → ℕ → ℕ :=
  (9576459100000000000 ▹ 50083865737390000000 ▹ 52784359513216000000 ▹ 66286828392346000000 ▹
   68987322168172000000 ▹ 71687815943998000000 ▹ 74388309719824000000 ▹ 77088803495650000000 ▹
   78583650059476000000 ▹ 79671135630802000000 ▹ 80712446612128000000 ▹ 81427643238454000000 ▹
   84341538020084000000 ▹ 84896911858285000000 ▹ 91471147891300000000 ▹ pad) ▹
  (72735739297083437500 ▹ 74210736770263000000 ▹ 81544616458973312500 ▹ 82971667095715375000 ▹
   84300883425957437500 ▹ 85616247379199500000 ▹ 86809403034691562500 ▹ 87451983507271531244 ▹
   88094563979851499988 ▹ 88737144452431468732 ▹ 89333223993380370003 ▹ 92102957116198400000 ▹
   92641590116843500000 ▹ 99717444246520000000 ▹ pad) ▹
  (75601692661212800000 ▹ 82512623926961800000 ▹ 83852436525711600000 ▹ 85087892530861400000 ▹
   86308572667211200000 ▹ 87398897285961000000 ▹ 88023306293457899994 ▹ 88647715300954799987 ▹
   89272124308451699980 ▹ 89860262710375461336 ▹ 92620385055939360000 ▹ 93157902000747400000 ▹
   100267197336868000000 ▹ pad) ▹
  (87295110518841737500 ▹ 88195992415817725000 ▹ 88959906283693712500 ▹ 89704426823769700000 ▹
   90283590165372101556 ▹ 90838067973099019778 ▹ 91392545780825937999 ▹ 91947023588552856220 ▹
   92495456295350918001 ▹ 95207524754644160000 ▹ 95739461420266900000 ▹ 103015962788608000000 ▹ pad) ▹
  (89006439819038950000 ▹ 89673396906060175000 ▹ 90320037173481400000 ▹ 90860528741254321867 ▹
   91401020309027243734 ▹ 91941511876800165601 ▹ 92482003444573087468 ▹ 93022495012346009334 ▹
   95724952694385120000 ▹ 96255773304170800000 ▹ 103565715878956000000 ▹ pad) ▹
  (90265041826101773500 ▹ 90856686746143372000 ▹ 91395256142782917734 ▹ 91933825539422463468 ▹
   92472394936062009201 ▹ 93010964332701554934 ▹ 93549533729341100667 ▹ 96242380634126080000 ▹
   96772085188074700000 ▹ 104115468969304000000 ▹ pad) ▹
  (91393336318805344000 ▹ 91929983544311513600 ▹ 92466630769817683200 ▹ 93003277995323852800 ▹
   93539925220830022400 ▹ 94076572446336192000 ▹ 96759808573867040000 ▹ 97288397071978600000 ▹
   104665222059652000000 ▹ pad) ▹
  (92464708841241162240 ▹ 92999434138170810880 ▹ 93534159435100459520 ▹ 94068884732030108160 ▹
   94603610028959756800 ▹ 97277236513608000000 ▹ 97804708955882500000 ▹ 105214975150000000000 ▹ pad) ▹
  (93532237506523938560 ▹ 94065040874877066240 ▹ 94597844243230193920 ▹ 95130647611583321600 ▹
   97794664453348960000 ▹ 98321020839786400000 ▹ 105764728240348000000 ▹ pad) ▹
  (94595922314653672960 ▹ 95126803754430279680 ▹ 95657685194206886400 ▹ 98312092393089920000 ▹
   98837332723690300000 ▹ 106314481330696000000 ▹ pad) ▹
  (95655763265630365440 ▹ 96184722776830451200 ▹ 98829520332830880000 ▹ 99353644607594200000 ▹
   106864234421044000000 ▹ pad) ▹
  (96711760359454016000 ▹ 99346948272571840000 ▹ 99869956491498100000 ▹ 107413987511392000000 ▹ pad) ▹
  (101934087971276640000 ▹ 102451515911017600000 ▹ 110162752963132000000 ▹ pad) ▹
  (102967827794921500000 ▹ 110712506053480000000 ▹ pad) ▹
  (118958802408700000000 ▹ pad) ▹
  (fun _ => pad)

private def plane1 : ℕ → ℕ → ℕ :=
  (85179546916985019534 ▹ 86009134091645125002 ▹ 90151931505297214844 ▹ 90933325780786145313 ▹
   91615442700713517269 ▹ 92295828073515889225 ▹ 92944917108029490991 ▹ 93429972574954769362 ▹
   93915028041880047733 ▹ 94400083508805326104 ▹ 94871385238801992513 ▹ 97160864249081445735 ▹
   97610627018056150000 ▹ 103783559478391000000 ▹ pad) ▹
  (86795693913070600002 ▹ 90725752508385475000 ▹ 91464103026457530000 ▹ 92103079985697255920 ▹
   92741133453136981840 ▹ 93353951379585352890 ▹ 93828505179466985236 ▹ 94303058979348617582 ▹
   94777612779230249928 ▹ 95240595988496767347 ▹ 97498058057940315450 ▹ 97941896144803660000 ▹
   104054633827182400000 ▹ pad) ▹
  (93587717645244793000 ▹ 94099565075042056000 ▹ 94531557329282875458 ▹ 94963549583523694915 ▹
   95395302019199994180 ▹ 95818621056584952470 ▹ 96241940093969910759 ▹ 96665259131354869048 ▹
   97086649736970641517 ▹ 99184027102234664025 ▹ 99598241778541210000 ▹ 105410005571139400000 ▹ pad) ▹
  (94564355892466052000 ▹ 94977427977351675479 ▹ 95390500062237298958 ▹ 95803572147122922437 ▹
   96216644232008545916 ▹ 96629716316894169394 ▹ 97042788401779792872 ▹ 97455860486665416350 ▹
   99521220911093533740 ▹ 99929510905288720000 ▹ 105681079919930800000 ▹ pad) ▹
  (95384178632766632285 ▹ 95790929288181589091 ▹ 96197677833853621646 ▹ 96604426379525654198 ▹
   97011174925197686750 ▹ 97417923470869719301 ▹ 97824672016541751852 ▹ 99858414719952403454 ▹
   100260780032036230000 ▹ 105952154268722200000 ▹ pad) ▹
  (96191355527500746460 ▹ 96591781019997603058 ▹ 96992206298754677516 ▹ 97392631577511751974 ▹
   97793056856268826431 ▹ 98193482135025900888 ▹ 100195608528811273168 ▹ 100592049158783740000 ▹
   106223228617513600000 ▹ pad) ▹
  (96985883536496464900 ▹ 97379985625515762454 ▹ 97774087714535060008 ▹ 98168189803554357562 ▹
   98562291892573655116 ▹ 100532802337670142882 ▹ 100923318285531250000 ▹ 106494302966305000000 ▹ pad) ▹
  (97767764572295012471 ▹ 98155543519074262488 ▹ 98543322465853512505 ▹ 98931101412632762521 ▹
   100869996146529012595 ▹ 101254587412278760000 ▹ 106765377315096400000 ▹ pad) ▹
  (98536999323613464968 ▹ 98918455128152667446 ▹ 99299910932691869924 ▹ 101207189955387882308 ▹
   101585856539026270000 ▹ 107036451663887800000 ▹ pad) ▹
  (99293587790451822387 ▹ 99668720452750977326 ▹ 101544383764246752020 ▹ 101917125665773780000 ▹
   107307526012679200000 ▹ pad) ▹
  (100037529972810084727 ▹ 101881577573105621732 ▹ 102248394792521290000 ▹ 107578600361470600000 ▹ pad) ▹
  (103567546617399970290 ▹ 103904740426258840000 ▹ 108933972105427600000 ▹ pad) ▹
  (104236009553006350000 ▹ 109205046454219000000 ▹ pad) ▹
  (113271161686090000000 ▹ pad) ▹
  (fun _ => pad)

private def plane2 : ℕ → ℕ → ℕ :=
  (87541960663194453335 ▹ 91273294413813720000 ▹ 91971547459840592000 ▹ 92570759149352979648 ▹
   93169970838865367296 ▹ 93750954985826976416 ▹ 94215514256131826000 ▹ 94680073526436675584 ▹
   95144632796741525167 ▹ 95599274417947704813 ▹ 97823236258073712480 ▹ 98260829087740744000 ▹
   104307129593203360000 ▹ pad) ▹
  (93982084282287430000 ▹ 94469994831803638565 ▹ 94892136959209906374 ▹ 95314157767507294576 ▹
   95735973017035094042 ▹ 96150559639456029815 ▹ 96565146261876965587 ▹ 96979732884297901359 ▹
   97392666565202392142 ▹ 99449127258740697626 ▹ 99855493802426164000 ▹ 105569608423308160000 ▹ pad) ▹
  (94919058805783898992 ▹ 95323792437588411545 ▹ 95728384530432564556 ▹ 96132976623276717567 ▹
   96537568716120870577 ▹ 96942160808965023587 ▹ 97346752901809176597 ▹ 97751344994653329607 ▹
   99774305458874094655 ▹ 100174426745363248000 ▹ 105822104189329120000 ▹ pad) ▹
  (95721916493692193959 ▹ 96119878790984136897 ▹ 96517839279925001906 ▹ 96915799768865866913 ▹
   97313760257806731919 ▹ 97711720746747596925 ▹ 98109681235688461930 ▹ 100099483659007491684 ▹
   100493359688300332000 ▹ 106074599955350080000 ▹ pad) ▹
  (96511223474747106623 ▹ 96902567518376675688 ▹ 97293911334017143803 ▹ 97685255149657611918 ▹
   98076598965298080033 ▹ 98467942780938548147 ▹ 100424661859140888712 ▹ 100812292631237416000 ▹
   106327095721371040000 ▹ pad) ▹
  (97287295182846818410 ▹ 97672022391338759225 ▹ 98056749599830700040 ▹ 98441476808322640855 ▹
   98826204016814581670 ▹ 100749840059274285740 ▹ 101131225574174500000 ▹ 106579591487392000000 ▹ pad) ▹
  (98050133043346417398 ▹ 98428243695354075571 ▹ 98806354347361733744 ▹ 99184464999369391915 ▹
   101075018259407682768 ▹ 101450158517111584000 ▹ 106832087253412960000 ▹ pad) ▹
  (98799737790877451101 ▹ 99171231886400826630 ▹ 99542725981924202158 ▹ 101400196459541079795 ▹
   101769091460048668000 ▹ 107084583019433920000 ▹ pad) ▹
  (99536109425439919516 ▹ 99900986964479012401 ▹ 101725374659674476821 ▹ 102088024402985752000 ▹
   107337078785454880000 ▹ pad) ▹
  (100259247947033822642 ▹ 102050552859807873847 ▹ 102406957345922836000 ▹ 107589574551475840000 ▹ pad) ▹
  (103676443860474858976 ▹ 104001622060608256000 ▹ 108852053381580640000 ▹ pad) ▹
  (104320555003545340000 ▹ 109104549147601600000 ▹ pad) ▹
  (112891985637916000000 ▹ pad) ▹
  (fun _ => pad)

private def plane3 : ℕ → ℕ → ℕ :=
  (95932133726724197824 ▹ 96322143615611551388 ▹ 96695035108845060954 ▹ 97067198687425292881 ▹
   97439328006210593350 ▹ 97810252553811416537 ▹ 98181177101412239723 ▹ 98552101649013062909 ▹
   98922750706361145263 ▹ 100774628041270865630 ▹ 101141753921850934000 ▹ 106367622684151960000 ▹ pad) ▹
  (96692573372373133952 ▹ 97055614738772091870 ▹ 97417806871408892541 ▹ 97779999004045693211 ▹
   98142191136682493880 ▹ 98504383269319294549 ▹ 98866575401956095218 ▹ 99228767534592895887 ▹
   101039728197776899230 ▹ 101399005945735888000 ▹ 106527225536320720000 ▹ pad) ▹
  (97410605798320002327 ▹ 97764626304996875927 ▹ 98118646510281903206 ▹ 98472666715566930485 ▹
   98826686920851957764 ▹ 99180707126136985042 ▹ 99534727331422012320 ▹ 101304828354282932830 ▹
   101656257969620842000 ▹ 106686828388489480000 ▹ pad) ▹
  (98110563210978907438 ▹ 98456500010272038838 ▹ 98802436510329475238 ▹ 99148373010386911638 ▹
   99494309510444348038 ▹ 99840246010501784437 ▹ 101569928510788966430 ▹ 101913509993505796000 ▹
   106846431240658240000 ▹ pad) ▹
  (98794353414598585960 ▹ 99132206220453743080 ▹ 99470059026308900200 ▹ 99807911832164057320 ▹
   100145764638019214439 ▹ 101835028667295000030 ▹ 102170762017390750000 ▹ 107006034092827000000 ▹ pad) ▹
  (99461975398603442033 ▹ 99791744576753140984 ▹ 100121513754902839934 ▹ 100451282933052538884 ▹
   102100128823801033629 ▹ 102428014041275704000 ▹ 107165636944995760000 ▹ pad) ▹
  (100113430127197381766 ▹ 100435115677641622547 ▹ 100756801228085863328 ▹ 102365228980307067227 ▹
   102685266065160658000 ▹ 107325239797164520000 ▹ pad) ▹
  (100748717600380405159 ▹ 101062319523119187771 ▹ 102630329136813100825 ▹ 102942518089045612000 ▹
   107484842649333280000 ▹ pad) ▹
  (101367837818152512213 ▹ 102895429293319134422 ▹ 103199770112930566000 ▹ 107644445501502040000 ▹ pad) ▹
  (104220930075849302406 ▹ 104486030232355336000 ▹ 108442459762345840000 ▹ pad) ▹
  (104743282256240290000 ▹ 108602062614514600000 ▹ pad) ▹
  (110996105397046000000 ▹ pad) ▹
  (fun _ => pad)

private def plane4 : ℕ → ℕ → ℕ :=
  (97047276285690980944 ▹ 97401979199008827935 ▹ 97755691339604158137 ▹ 98109403480199488339 ▹
   98463115620794818540 ▹ 98816827761390148741 ▹ 99170539901985478942 ▹ 99524252042580809143 ▹
   101292812745557460145 ▹ 101643921785810416000 ▹ 106668249805719040000 ▹ pad) ▹
  (97748343659245564000 ▹ 98093575807799423733 ▹ 98438807956353283466 ▹ 98784040104907143199 ▹
   99129272253461002932 ▹ 99474504402014862665 ▹ 99819736550568722398 ▹ 101545897293338021059 ▹
   101888837625884944000 ▹ 106809274075117360000 ▹ pad) ▹
  (98430431158225267601 ▹ 98767286508651111468 ▹ 99104141545591941525 ▹ 99440996582532771582 ▹
   99777851619473601639 ▹ 100114706656414431695 ▹ 101798981841118581973 ▹ 102133753465959472000 ▹
   106950298344515680000 ▹ pad) ▹
  (99095765060948939470 ▹ 99424242986276739851 ▹ 99752720911604540232 ▹ 100081198836932340612 ▹
   100409676762260140992 ▹ 102052066388899142887 ▹ 102378669306034000000 ▹ 107091322613914000000 ▹ pad) ▹
  (99744343869654846959 ▹ 100064444753032954066 ▹ 100384545636411061172 ▹ 100704646519789168277 ▹
   102305150936679703801 ▹ 102623585146108528000 ▹ 107232346883312320000 ▹ pad) ▹
  (100376168594461367898 ▹ 100687892435889781730 ▹ 100999616277318195561 ▹ 102558235484460264713 ▹
   102868500986183056000 ▹ 107373371152710640000 ▹ pad) ▹
  (100991239235368502287 ▹ 101294586034847222844 ▹ 102811320032240825625 ▹ 103113416826257584000 ▹
   107514395422108960000 ▹ pad) ▹
  (101589555792376250127 ▹ 103064404580021386537 ▹ 103358332666332112000 ▹ 107655419691507280000 ▹ pad) ▹
  (104329827318924191092 ▹ 104582911866704752000 ▹ 108360541038498880000 ▹ pad) ▹
  (104827827706779280000 ▹ 108501565307897200000 ▹ pad) ▹
  (110616929348872000000 ▹ pad) ▹
  (fun _ => pad)

private def plane5 : ℕ → ℕ → ℕ :=
  (98085149523873181000 ▹ 98421955388500798000 ▹ 98758456472890029129 ▹ 99094957557279260258 ▹
   99431458641668491387 ▹ 99767959726057722516 ▹ 100104460810446953645 ▹ 101786966232393109288 ▹
   102121417282149046000 ▹ 106931719761745240000 ▹ pad) ▹
  (98749885989297729528 ▹ 99077816590094661055 ▹ 99405618654689498440 ▹ 99733420719284335825 ▹
   100061222783879173210 ▹ 100389024848474010595 ▹ 102028035171448197516 ▹ 102353996938413148000 ▹
   107054165448373120000 ▹ pad) ▹
  (99397176707299292980 ▹ 99716279752099736622 ▹ 100035382796900180263 ▹ 100354485841700623904 ▹
   100673588886501067544 ▹ 102269104110503285744 ▹ 102586576594677250000 ▹ 107176611135001000000 ▹ pad) ▹
  (100026712340706251885 ▹ 100337144929312767147 ▹ 100647577517919282409 ▹ 100958010106525797670 ▹
   102510173049558373972 ▹ 102819156250941352000 ▹ 107299056821628880000 ▹ pad) ▹
  (100638907061725354030 ▹ 100940669194137940912 ▹ 101242431326550527794 ▹ 102751241988613462199 ▹
   103051735907205454000 ▹ 107421502508256760000 ▹ pad) ▹
  (101233760870356599415 ▹ 101526852546575257917 ▹ 102992310927668550425 ▹ 103284315563469556000 ▹
   107543948194884640000 ▹ pad) ▹
  (101811273766599988040 ▹ 103233379866723638651 ▹ 103516895219733658000 ▹ 107666393881512520000 ▹ pad) ▹
  (104438724561999079778 ▹ 104679793501054168000 ▹ 108278622314651920000 ▹ pad) ▹
  (104912373157318270000 ▹ 108401068001279800000 ▹ pad) ▹
  (110237753300698000000 ▹ pad) ▹
  (fun _ => pad)

private def plane6 : ℕ → ℕ → ℕ :=
  (99069044230584941651 ▹ 99388202471872153773 ▹ 99706967586306115917 ▹ 100025732700740078060 ▹
   100344497815174040203 ▹ 100663262929608002346 ▹ 102257088501777813059 ▹ 102574240410866824000 ▹
   107158032552230560000 ▹ pad) ▹
  (99698588353649646490 ▹ 100008316517922733392 ▹ 100318044682195820294 ▹ 100627772846468907195 ▹
   100937501010741994096 ▹ 102486141832107428601 ▹ 102794483883320500000 ▹ 107261899656088000000 ▹ pad) ▹
  (100309080811757656810 ▹ 100609845105592580228 ▹ 100910609399427503645 ▹ 101211373693262427062 ▹
   102715195162437044143 ▹ 103014727355774176000 ▹ 107365766759945440000 ▹ pad) ▹
  (100901645528989340161 ▹ 101193445952386100094 ▹ 101485246375782860026 ▹ 102944248492766659684 ▹
   103234970828227852000 ▹ 107469633863802880000 ▹ pad) ▹
  (101476282505344696542 ▹ 101759119058303292990 ▹ 103173301823096275225 ▹ 103455214300681528000 ▹
   107573500967660320000 ▹ pad) ▹
  (102032991740823725953 ▹ 103402355153425890765 ▹ 103675457773135204000 ▹ 107677368071517760000 ▹ pad) ▹
  (104547621805073968464 ▹ 104776675135403584000 ▹ 108196703590804960000 ▹ pad) ▹
  (104996918607857260000 ▹ 108300570694662400000 ▹ pad) ▹
  (109858577252524000000 ▹ pad) ▹
  (fun _ => pad)

private def plane7 : ℕ → ℕ → ℕ :=
  (100000000000000000000 ▹ 100300353283745730162 ▹ 100600706567491460324 ▹ 100901059851237190486 ▹
   101201413134982920648 ▹ 102703179553711571458 ▹ 103002391171963750000 ▹ 107347188177175000000 ▹ pad) ▹
  (100591449282809061735 ▹ 100882545281872393308 ▹ 101173641280935724881 ▹ 101464737279999056454 ▹
   102920217275315714314 ▹ 103210298460607000000 ▹ 107432476698262000000 ▹ pad) ▹
  (101164383996253326292 ▹ 101446222710634259275 ▹ 101728061425015192258 ▹ 103137254996919857169 ▹
   103418205749250250000 ▹ 107517765219349000000 ▹ pad) ▹
  (101718804140332793668 ▹ 101991385570031328061 ▹ 103354292718524000024 ▹ 103626113037893500000 ▹
   107603053740436000000 ▹ pad) ▹
  (102254709715047463864 ▹ 103571330440128142879 ▹ 103834020326536750000 ▹ 107688342261523000000 ▹ pad) ▹
  (104656519048148857150 ▹ 104873556769753000000 ▹ 108114784866958000000 ▹ pad) ▹
  (105081464058396250000 ▹ 108200073388045000000 ▹ pad) ▹
  (109479401204350000000 ▹ pad) ▹
  (fun _ => pad)

private def plane8 : ℕ → ℕ → ℕ :=
  (100872981516740764264 ▹ 101154513750672466792 ▹ 101436045984604169320 ▹ 101717578218535871848 ▹
   103125239388194384484 ▹ 103405869565439824000 ▹ 107499186636578560000 ▹ pad) ▹
  (101426482219472540275 ▹ 101698450688272613758 ▹ 101970419157072687241 ▹ 103330261501073054654 ▹
   103601440670272648000 ▹ 107565896574895120000 ▹ pad) ▹
  (101960855391941058196 ▹ 102223260095609502634 ▹ 103535283613951724823 ▹ 103797011775105472000 ▹
   107632606513211680000 ▹ pad) ▹
  (102476101034146318027 ▹ 103740305726830394992 ▹ 103992582879938296000 ▹ 107699316451528240000 ▹ pad) ▹
  (104765416291223745835 ▹ 104970438404102416000 ▹ 108032866143111040000 ▹ pad) ▹
  (105166009508935240000 ▹ 108099576081427600000 ▹ pad) ▹
  (109100225156176000000 ▹ pad) ▹
  (fun _ => pad)

private def plane9 : ℕ → ℕ → ℕ :=
  (101688580442691754258 ▹ 101950678665910968241 ▹ 102212776889130182224 ▹ 103523268005226252138 ▹
   103784675591295046000 ▹ 107614027930441240000 ▹ pad) ▹
  (102202906643549322724 ▹ 102455134621187677207 ▹ 103716274509379449622 ▹ 103967910512317444000 ▹
   107662159285987360000 ▹ pad) ▹
  (102697492353245172190 ▹ 103909281013532647105 ▹ 104151145433339842000 ▹ 107710290641533480000 ▹ pad) ▹
  (104874313534298634520 ▹ 105067320038451832000 ▹ 107950947419264080000 ▹ pad) ▹
  (105250554959474230000 ▹ 107999078774810200000 ▹ pad) ▹
  (108721049108002000000 ▹ pad) ▹
  (fun _ => pad)

private def plane10 : ℕ → ℕ → ℕ :=
  (102444957895157587252 ▹ 102687009146765851780 ▹ 103897265404807174420 ▹ 104138809249529416000 ▹
   107691712058763040000 ▹ pad) ▹
  (102918883672344026353 ▹ 104078256300234899218 ▹ 104309707986741388000 ▹ 107721264831538720000 ▹ pad) ▹
  (104983210777373523205 ▹ 105164201672801248000 ▹ 107869028695417120000 ▹ pad) ▹
  (105335100410013220000 ▹ 107898581468192800000 ▹ pad) ▹
  (108341873059828000000 ▹ pad) ▹
  (fun _ => pad)

private def plane11 : ℕ → ℕ → ℕ :=
  (103140274991442880516 ▹ 104247231586937151330 ▹ 104468270540142934000 ▹ 107732239021543960000 ▹ pad) ▹
  (105092108020448411890 ▹ 105261083307150664000 ▹ 107787109971570160000 ▹ pad) ▹
  (105419645860552210000 ▹ 107798084161575400000 ▹ pad) ▹
  (107962697011654000000 ▹ pad) ▹
  (fun _ => pad)

private def plane12 : ℕ → ℕ → ℕ :=
  (105636594235822855315 ▹ 105745491478897744000 ▹ 107377516352335360000 ▹ pad) ▹
  (105842373113247160000 ▹ 107295597628488400000 ▹ pad) ▹
  (106066816770784000000 ▹ pad) ▹
  (fun _ => pad)

private def plane13 : ℕ → ℕ → ℕ :=
  (105926918563786150000 ▹ 107195100321871000000 ▹ pad) ▹
  (105687640722610000000 ▹ pad) ▹
  (fun _ => pad)

private def plane14 : ℕ → ℕ → ℕ :=
  (100000000000000000000 ▹ pad) ▹
  (fun _ => pad)

private def planes : ℕ → ℕ → ℕ → ℕ :=
  plane0 ▹ plane1 ▹ plane2 ▹ plane3 ▹ plane4 ▹ plane5 ▹ plane6 ▹ plane7 ▹
  plane8 ▹ plane9 ▹ plane10 ▹ plane11 ▹ plane12 ▹ plane13 ▹ plane14 ▹ (fun _ _ => pad)

def entry (i j k : ℕ) : ℕ :=
  let lo := min i (min j k)
  let hi := max i (max j k)
  let mid := i + j + k - lo - hi
  planes lo (mid - lo) (hi - mid)

/-! ## Exact comparisons -/

def hinge (x w a b : ℕ) : ℕ :=
  w * (425040 / (25 - x)) * ((25 - x) * a - (25 + x) * b)

def score (a b : ℕ) : ℕ :=
  425040 * 567310 * (b - a) +
  hinge 1 184014 a b + hinge 2 19989 a b + hinge 3 135037 a b +
  hinge 4 52339 a b + hinge 9 8253 a b + hinge 10 33058 a b

-- Each summand chooses the first argument as the minority position.
def mass0 (i j k : ℕ) : ℕ := plus i * (minus j * minus k)
def mass1 (i j k : ℕ) : ℕ := minus i * (plus j * plus k)

def row (i j k : ℕ) : ℕ :=
  score (plus i) (minus i) * (minus j * minus k) +
  (score (minus j) (plus j) * (plus i * minus k) +
   score (minus k) (plus k) * (plus i * minus j))

def total (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) : ℕ :=
  f i j k + f j i k + f k i j

def vertex (i j k : ℕ) : Bool :=
  Nat.ble (offset + 2629 * score (total mass0 i j k) (total mass1 i j k))
          (entry i j k + 1000 * total row i j k)

def chord (i j t : ℕ) : Bool :=
  Nat.ble ((plus (t+2) - plus (t+1)) * entry i j t +
           (plus (t+1) - plus t) * entry i j (t+2))
          ((plus (t+2) - plus t) * entry i j (t+1))

def every (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun i prev => p i && prev) n

def layer (k : ℕ) : Bool :=
  every (k+1) fun j =>
    (every (j+1) fun i => vertex i j k) && (every 13 fun t => chord j k t)

private theorem layer0 : layer 0 = true := rfl
private theorem layer1 : layer 1 = true := rfl
private theorem layer2 : layer 2 = true := rfl
private theorem layer3 : layer 3 = true := rfl
private theorem layer4 : layer 4 = true := rfl
private theorem layer5 : layer 5 = true := rfl
private theorem layer6 : layer 6 = true := rfl
private theorem layer7 : layer 7 = true := rfl
private theorem layer8 : layer 8 = true := rfl
private theorem layer9 : layer 9 = true := rfl
private theorem layer10 : layer 10 = true := rfl
private theorem layer11 : layer 11 = true := rfl
private theorem layer12 : layer 12 = true := rfl
private theorem layer13 : layer 13 = true := rfl
private theorem layer14 : layer 14 = true := rfl

/-! ## Coverage of the full cube -/

private theorem extend {p : ℕ → Bool} {n : ℕ} (last : p n = true)
    (prev : every n p = true) : every (n+1) p = true := by
  change (p n && every n p) = true
  rw [last, prev]
  rfl

private theorem atIndex {p : ℕ → Bool} {n : ℕ} (h : every n p = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    change (p n && every n p) = true at h
    have pair := (Bool.and_eq_true_iff _ _).mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
    · exact e.symm ▸ pair.1
    · exact ih pair.2 lt

theorem checked : every 15 layer = true :=
  extend layer14 <| extend layer13 <| extend layer12 <| extend layer11 <| extend layer10 <|
  extend layer9 <| extend layer8 <| extend layer7 <| extend layer6 <| extend layer5 <|
  extend layer4 <| extend layer3 <| extend layer2 <| extend layer1 <| extend layer0 rfl

private theorem pair_checks {j k : ℕ} (hjk : j ≤ k) (hk : k < 15) :
    (every (j+1) fun i => vertex i j k) = true ∧ (every 13 fun t => chord j k t) = true := by
  have h := atIndex checked hk
  unfold layer at h
  exact (Bool.and_eq_true_iff _ _).mp (atIndex h (Nat.lt_succ_of_le hjk))

theorem entry_swap12 (i j k : ℕ) : entry i j k = entry j i k := by
  unfold entry
  rw [min_left_comm i j, max_left_comm i j, add_comm i j]

theorem entry_swap23 (i j k : ℕ) : entry i j k = entry i k j := by
  unfold entry
  rw [min_comm j k, max_comm j k, add_right_comm i j k]

private theorem mass0_sym (i j k : ℕ) : mass0 i j k = mass0 i k j := by
  unfold mass0
  rw [mul_comm (minus j)]

private theorem mass1_sym (i j k : ℕ) : mass1 i j k = mass1 i k j := by
  unfold mass1
  rw [mul_comm (plus j)]

private theorem row_sym (i j k : ℕ) : row i j k = row i k j := by
  unfold row
  rw [mul_comm (minus j), add_comm (score (minus j) (plus j) * _)]

private theorem total_swap12 {f : ℕ → ℕ → ℕ → ℕ} (hf : ∀ i j k, f i j k = f i k j)
    (i j k : ℕ) : total f i j k = total f j i k := by
  unfold total
  rw [hf k i j, add_comm (f i j k)]

private theorem total_swap23 {f : ℕ → ℕ → ℕ → ℕ} (hf : ∀ i j k, f i j k = f i k j)
    (i j k : ℕ) : total f i j k = total f i k j := by
  unfold total
  rw [hf i j k, add_right_comm]

private theorem vertex_swap12 (i j k : ℕ) : vertex i j k = vertex j i k := by
  unfold vertex
  rw [total_swap12 mass0_sym, total_swap12 mass1_sym, total_swap12 row_sym, entry_swap12]

private theorem vertex_swap23 (i j k : ℕ) : vertex i j k = vertex i k j := by
  unfold vertex
  rw [total_swap23 mass0_sym, total_swap23 mass1_sym, total_swap23 row_sym, entry_swap23]

-- Inserting c into an already ordered pair covers three permutations.
-- Swapping the original pair covers the other three, including ties.
theorem of_sorted {n : ℕ} {p : ℕ → ℕ → ℕ → Bool}
    (s₁ : ∀ i j k, p i j k = p j i k) (s₂ : ∀ i j k, p i j k = p i k j)
    (sorted : ∀ {a b c}, a ≤ b → b ≤ c → c < n → p a b c = true)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) : p i j k = true := by
  have insert {a b c : ℕ} (hab : a ≤ b) (hb : b < n) (hc : c < n) :
      p a b c = true := by
    rcases Nat.le_total b c with h | h
    · exact sorted hab h hc
    rw [s₂]
    rcases Nat.le_total a c with g | g
    · exact sorted g h hb
    rw [s₁]
    exact sorted g hab hb
  rcases Nat.le_total i j with h | h
  · exact insert h hj hk
  rw [s₁]
  exact insert h hi hk

theorem vertex_bound {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    offset + 2629 * score (total mass0 i j k) (total mass1 i j k) ≤
      entry i j k + 1000 * total row i j k :=
  Nat.le_of_ble_eq_true (of_sorted vertex_swap12 vertex_swap23
    (fun hab hbc hc => atIndex (pair_checks hbc hc).1 (Nat.lt_succ_of_le hab)) hi hj hk)

def IntegerChord (f : ℕ → ℕ) (t : ℕ) : Prop :=
  (plus (t+2) - plus (t+1)) * f t + (plus (t+1) - plus t) * f (t+2) ≤
    (plus (t+2) - plus t) * f (t+1)

theorem chord_bound {i j t : ℕ} (hi : i < 15) (hj : j < 15) (ht : t < 13) :
    IntegerChord (entry i j) t := by
  suffices chord i j t = true from Nat.le_of_ble_eq_true this
  rcases Nat.le_total i j with h | h
  · exact atIndex (pair_checks h hj).2 ht
  have swap : chord i j t = chord j i t := by
    unfold chord
    rw [entry_swap12 i j t, entry_swap12 i j (t+2), entry_swap12 i j (t+1)]
  rw [swap]
  exact atIndex (pair_checks h hi).2 ht

theorem integer_axes {i j t : ℕ} (hi : i < 15) (hj : j < 15) (ht : t < 13) :
    IntegerChord (fun z => entry z i j) t ∧
    IntegerChord (fun z => entry i z j) t ∧
    IntegerChord (fun z => entry i j z) t := by
  have h₂ (z : ℕ) : entry i z j = entry i j z := entry_swap23 i z j
  have h₁ (z : ℕ) : entry z i j = entry i j z := (entry_swap12 z i j).trans (h₂ z)
  have h := chord_bound hi hj ht
  refine ⟨?_, ?_, h⟩
  · rw [IntegerChord, h₁, h₁, h₁]
    exact h
  · rw [IntegerChord, h₂, h₂, h₂]
    exact h

theorem center_entry : entry 7 7 7 = offset := rfl

noncomputable section

/-! ## From truncated natural subtraction to the seven real hinges -/

def term (x w a b : ℝ) : ℝ :=
  w * max (a - (25+x)/(25-x) * b) 0

def H (a b : ℝ) : ℝ :=
  (567310 * max (b-a) 0 +
   term 1 184014 a b + term 2 19989 a b + term 3 135037 a b +
   term 4 52339 a b + term 9 8253 a b + term 10 33058 a b) / 1000000

private theorem cast_gap (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

-- The same proof applies at every positive knot with the indicated exact division.
theorem cast_hinge (x w a b : ℕ) (hx : x < 25)
    (hd : 425040 / (25-x) * (25-x) = 425040) :
    (hinge x w a b : ℝ) = 425040 * term x w a b := by
  have hp : 0 < 25 - (x : ℝ) := by
    apply sub_pos.mpr
    exact_mod_cast hx
  have hu : ((425040 / (25-x) : ℕ) : ℝ) * (25 - (x : ℝ)) = 425040 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hd
    rw [Nat.cast_mul, Nat.cast_sub hx.le, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  have hm : (25 - (x : ℝ)) * max ((a : ℝ) - (25+x)/(25-x) * b) 0 =
      max ((25 - (x : ℝ)) * a - (25+x) * b) 0 := by
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub, ← mul_assoc,
        mul_div_cancel₀ _ hp.ne']
  unfold hinge term
  rw [Nat.cast_mul, Nat.cast_mul, cast_gap, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hx.le, Nat.cast_add, Nat.cast_ofNat, ← hm, ← hu]
  ring

theorem cast_score (a b : ℕ) :
    (score a b : ℝ) = (425040 * 1000000) * H a b := by
  unfold score
  simp only [Nat.cast_add]
  rw [cast_hinge 1 _ a b (by decide) rfl, cast_hinge 2 _ a b (by decide) rfl,
      cast_hinge 3 _ a b (by decide) rfl, cast_hinge 4 _ a b (by decide) rfl,
      cast_hinge 9 _ a b (by decide) rfl, cast_hinge 10 _ a b (by decide) rfl]
  simp only [Nat.cast_mul, cast_gap, Nat.cast_ofNat, Nat.cast_one, H]
  ring

private theorem term_scale (x w a b t : ℝ) (ht : 0 ≤ t) :
    term x w (t*a) (t*b) = t * term x w a b := by
  unfold term
  rw [mul_left_comm ((25+x)/(25-x)) t, ← mul_sub, mul_left_comm t w,
      mul_max_of_nonneg _ _ ht, mul_zero]

theorem H_scale (a b t : ℝ) (ht : 0 ≤ t) : H (t*a) (t*b) = t * H a b := by
  have h : max (t*b - t*a) 0 = t * max (b-a) 0 := by
    rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_sub]
  simp only [H, term_scale _ _ a b t ht, h]
  ring

theorem H_nonneg (a b : ℝ) : 0 ≤ H a b := by
  unfold H term
  apply div_nonneg _ (by norm_num)
  repeat' apply add_nonneg
  all_goals exact mul_nonneg (by norm_num) (le_max_right _ _)

/-! ## Grid and likelihoods -/

def knot (i : ℕ) : ℝ := (plus i : ℝ) - 25

private theorem plus_bound {i : ℕ} (hi : i < 15) : plus i ≤ 50 := by
  have h : (every 15 fun j => Nat.ble (plus j) 50) = true := rfl
  exact Nat.ble_eq.mp (atIndex h hi)

private theorem plus_lt {i j : ℕ} (hij : i < j) (hj : j < 15) : plus i < plus j := by
  have h : (every 15 fun b => every b fun a => Nat.ble (plus a + 1) (plus b)) = true := rfl
  exact Nat.ble_eq.mp (atIndex (atIndex h hj) hij)

theorem knots : (List.range 15).map knot =
    [-25, -10, -9, -4, -3, -2, -1, 0, 1, 2, 3, 4, 9, 10, 25] := by
  have h : (List.range 15).map plus =
      [0, 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 50] := rfl
  change ((List.range 15).map plus).map (fun x : ℕ => (x : ℝ) - 25) = _
  rw [h]
  norm_num

theorem knot_strict {i j : ℕ} (hij : i < j) (hj : j < 15) : knot i < knot j :=
  sub_lt_sub_right (Nat.cast_lt.mpr (plus_lt hij hj)) 25

theorem knot_center : knot 7 = 0 := by
  have h : plus 7 = 25 := rfl
  rw [knot, h, Nat.cast_ofNat, sub_self]

private theorem cast_plus (i : ℕ) : (plus i : ℝ) = 25 + knot i := by
  unfold knot
  ring

private theorem cast_minus {i : ℕ} (hi : i < 15) : (minus i : ℝ) = 25 - knot i := by
  rw [minus, Nat.cast_sub (plus_bound hi), Nat.cast_ofNat, knot]
  ring

-- In the first summand the minority is at position one, then two, then three.
def M₀ (s t u : ℝ) : ℝ :=
  ((25+s) * ((25-t) * (25-u)) + (25+t) * ((25-s) * (25-u)) +
   (25+u) * ((25-s) * (25-t))) / 3

def M₁ (s t u : ℝ) : ℝ :=
  ((25-s) * ((25+t) * (25+u)) + (25-t) * ((25+s) * (25+u)) +
   (25-u) * ((25+s) * (25+t))) / 3

-- One minority position, three choices of the child whose score is charged.
def costRow (s t u : ℝ) : ℝ :=
  H (25+s) (25-s) * ((25-t) * (25-u)) +
  (H (25-t) (25+t) * ((25+s) * (25-u)) +
   H (25-u) (25+u) * ((25+s) * (25-t)))

def B (s t u : ℝ) : ℝ :=
  (costRow s t u + costRow t s u + costRow u s t) / 3

def deficit (s t u : ℝ) : ℝ := (2629 / 1000) * H (M₀ s t u) (M₁ s t u) - B s t u

private theorem cast_mass0 {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    (total mass0 i j k : ℝ) = 3 * M₀ (knot i) (knot j) (knot k) := by
  simp only [total, mass0, Nat.cast_add, Nat.cast_mul, cast_plus,
             cast_minus hi, cast_minus hj, cast_minus hk, M₀]
  ring

private theorem cast_mass1 {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    (total mass1 i j k : ℝ) = 3 * M₁ (knot i) (knot j) (knot k) := by
  simp only [total, mass1, Nat.cast_add, Nat.cast_mul, cast_plus,
             cast_minus hi, cast_minus hj, cast_minus hk, M₁]
  ring

private theorem cast_row {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    (row i j k : ℝ) = (425040 * 1000000) * costRow (knot i) (knot j) (knot k) := by
  simp only [row, Nat.cast_add, Nat.cast_mul, cast_score, cast_plus,
             cast_minus hi, cast_minus hj, cast_minus hk, costRow]
  ring

private theorem cast_cost {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    (total row i j k : ℝ) = (425040 * 1000000) * 3 * B (knot i) (knot j) (knot k) := by
  rw [total, Nat.cast_add, Nat.cast_add, cast_row hi hj hk,
      cast_row hj hi hk, cast_row hk hi hj, B]
  ring

/-! ## Real certificate, in the original normalization -/

def scale : ℝ := 1000 * 3 * 1000000 * 425040
def table (i j k : ℕ) : ℝ := ((entry i j k : ℝ) - offset) / scale

theorem scale_pos : 0 < scale := by norm_num [scale]

-- This equality also transports exact ties, without dividing by a score.
theorem scaled_slack {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    scale * (table i j k - deficit (knot i) (knot j) (knot k)) =
      ((entry i j k + 1000 * total row i j k : ℕ) : ℝ) -
      ((offset + 2629 * score (total mass0 i j k) (total mass1 i j k) : ℕ) : ℝ) := by
  rw [mul_sub, table, mul_div_cancel₀ _ scale_pos.ne']
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_score, cast_mass0 hi hj hk,
             cast_mass1 hi hj hk, cast_cost hi hj hk, H_scale _ _ 3 (by norm_num), scale, deficit]
  ring

theorem table_majorizes {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    deficit (knot i) (knot j) (knot k) ≤ table i j k := by
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_left scale_pos).mp
  rw [scaled_slack hi hj hk]
  exact sub_nonneg.mpr (Nat.cast_le.mpr (vertex_bound hi hj hk))

def Adjacent (f : ℕ → ℝ) (t : ℕ) : Prop :=
  (knot (t+2) - knot (t+1)) * f t + (knot (t+1) - knot t) * f (t+2) ≤
    (knot (t+2) - knot t) * f (t+1)

-- An arbitrary vertical translation cancels from both sides of a chord.
theorem cast_chord {f : ℕ → ℕ} {t : ℕ} (ht : t < 13) (h : IntegerChord f t)
    (d s : ℝ) (hs : 0 < s) : Adjacent (fun z => ((f z : ℝ) - d) / s) t := by
  have hc : t+2 < 15 := Nat.add_lt_add_right ht 2
  have hb : t+1 < 15 := Nat.lt_trans (Nat.lt_succ_self _) hc
  have hbc := plus_lt (Nat.lt_succ_self (t+1)) hc
  have hab := plus_lt (Nat.lt_succ_self t) hb
  unfold IntegerChord at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hbc.le, Nat.cast_sub hab.le,
             Nat.cast_sub (le_trans hab.le hbc.le)] at h'
  simp only [Adjacent, knot, ← mul_div_assoc, ← add_div]
  rw [div_le_div_iff hs hs, mul_le_mul_iff_of_pos_right hs]
  linarith only [h']

theorem three_axes {i j t : ℕ} (hi : i < 15) (hj : j < 15) (ht : t < 13) :
    Adjacent (fun z => table z i j) t ∧
    Adjacent (fun z => table i z j) t ∧
    Adjacent (fun z => table i j z) t := by
  obtain ⟨x, y, z⟩ := integer_axes hi hj ht
  exact ⟨cast_chord ht x offset scale scale_pos, cast_chord ht y offset scale scale_pos,
         cast_chord ht z offset scale scale_pos⟩

theorem center : table 7 7 7 = 0 := by
  rw [table, center_entry, sub_self, zero_div]

/-- The complete finite obligation, with no assumption on the search procedure. -/
theorem seven_terms :
    (∀ i j k : Fin 15, deficit (knot i) (knot j) (knot k) ≤ table i j k) ∧
    (∀ i j : Fin 15, ∀ t : Fin 13,
      Adjacent (fun z => table z i j) t ∧
      Adjacent (fun z => table i z j) t ∧
      Adjacent (fun z => table i j z) t) ∧
    (knot 7 = 0 ∧ table 7 7 7 = 0) :=
  ⟨fun i j k => table_majorizes i.isLt j.isLt k.isLt,
   fun i j t => three_axes i.isLt j.isLt t.isLt, knot_center, center⟩

/-! ## A falsification test for the fixed table -/

private theorem edge₁₃ : knot 13 = 10 := by
  rw [knot, show plus 13 = 35 from rfl]
  norm_num

private theorem edge₁₄ : knot 14 = 25 := by
  rw [knot, show plus 14 = 50 from rfl]
  norm_num

/-- This particular table cannot certify a larger rate. -/
theorem rate_at_edge (r : ℝ) :
    r * H (M₀ 10 25 25) (M₁ 10 25 25) - B 10 25 25 ≤ table 13 14 14 ↔
    r ≤ 2629 / 1000 := by
  have tight : entry 13 14 14 + 1000 * total row 13 14 14 =
      offset + 2629 * score (total mass0 13 14 14) (total mass1 13 14 14) := rfl
  have h := scaled_slack (i := 13) (j := 14) (k := 14) (by decide) (by decide) (by decide)
  rw [tight, sub_self, edge₁₃, edge₁₄] at h
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left scale_pos.ne')
  have hp : 0 < H (M₀ 10 25 25) (M₁ 10 25 25) := by
    norm_num [H, term, M₀, M₁, max_def]
  rw [heq, deficit, sub_le_sub_iff_right, mul_le_mul_iff_of_pos_right hp]

/-- Exact range of real rates with the entries, normalization and H held fixed. -/
theorem fixed_table_rate (r : ℝ) :
    (∀ i j k : Fin 15,
      r * H (M₀ (knot i) (knot j) (knot k)) (M₁ (knot i) (knot j) (knot k)) -
        B (knot i) (knot j) (knot k) ≤ table i j k) ↔ r ≤ 2629 / 1000 := by
  constructor
  · intro all
    apply (rate_at_edge r).mp
    have h := all ⟨13, by decide⟩ ⟨14, by decide⟩ ⟨14, by decide⟩
    simpa only [edge₁₃, edge₁₄] using h
  · intro hr i j k
    exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hr (H_nonneg _ _)) _)
      (seven_terms.1 i j k)

#print axioms checked
#print axioms vertex_bound
#print axioms integer_axes
#print axioms center_entry
#print axioms knots
#print axioms knot_strict
#print axioms scaled_slack
#print axioms seven_terms
#print axioms rate_at_edge
#print axioms fixed_table_rate

end
end SevenTerms
